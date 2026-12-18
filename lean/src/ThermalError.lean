import SmallRatio
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

def errorMass (f : Vel d → ℝ) := ∫⁻ v, ENNReal.ofReal (weight2 v) * devSq f v

lemma thermal_test [NeZero d] (a : ℝ) (b : Vel d) (c : ℝ) :
    SqInt (fun x => quad a b c x * bell x) := by
  have h := bell_weight (d:=d) |>.scale (|a|+‖b‖+|c|)
  refine ⟨by fun_prop,h.int.mono' (by fun_prop) ?_⟩
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),← sq_abs,
    abs_mul,abs_of_pos (bell_pos x),← mul_assoc]
  exact pow_le_pow_left₀ (by have := bell_pos x; positivity)
    (mul_le_mul_of_nonneg_right (quad_bound _ _ _ _) (bell_pos _).le) 2

lemma thermal_pair (u : Vel d → ℝ) (a : ℝ) (b : Vel d) (c : ℝ) :
    (∫ x, perturb u x * quad a b c x) = pair2 u (fun x => quad a b c x * bell x) := by
  unfold pair2
  congr 1
  funext x
  unfold perturb
  ring

variable {H₀ t : ℝ} {f : Vel d → ℝ}

lemma Gas.signed (h : Gas H₀ f) (ht : 0 < t) (x : Vel d) :
    f x - maxwell x - 2*t * perturb (normalized f t) x = (deviation f x)^2 := by
  have hh : t * perturb (normalized f t) x = √(maxwell x) * deviation f x := by
    rw [perturb,normalized,localRoot,mul_left_comm t,← mul_assoc t,mul_inv_cancel₀ ht.ne',
      one_mul,← mul_assoc,← sq,bell_sq]
  rw [mul_assoc 2 t,hh,deviation]
  nlinarith [sq_sqrt (h.pos x),sq_sqrt (maxwell_pos x).le]

lemma Gas.error_est (h : Gas H₀ f) (ht : 0 < t) (a : ℝ) (b : Vel d) (c : ℝ) :
    ‖2 * ∫ x, perturb (normalized f t) x * quad a b c x‖ₑ ≤
    ENNReal.ofReal (|a|+‖b‖+|c|) * (ENNReal.ofReal t⁻¹ * errorMass f) := by
  letI : NeZero d := ⟨by have := h.dim; omega⟩
  have hi := h.normal.free
  have hu := perturb_finite (h.normalized_sq t)
  let F := fun x : Vel d => (f - maxwell (d:=d)) x * quad a b c x -
    (2*t)*(perturb (normalized f t) x * quad a b c x)
  have he (x : Vel d) : F x = (deviation f x)^2 * quad a b c x := by
    rw [← h.signed ht x]
    simp only [F,Pi.sub_apply,sub_mul,mul_assoc]
  have hh : (∫ x, F x) = (-t)*(2*∫ x, perturb (normalized f t) x * quad a b c x) := by
    unfold F
    rw [integral_sub (hi.finite.test _ _ _) ((hu.test _ _ _).const_mul _),hi.zero,integral_const_mul]
    ring
  have hk := enorm_integral_le_lintegral_enorm (μ:=volume) F
  rw [hh,enorm_mul,Real.enorm_eq_ofReal_abs,abs_neg,abs_of_pos ht] at hk
  apply cancel_finite (ENNReal.ofReal_pos.mpr ht) ENNReal.ofReal_ne_top
  refine hk.trans ?_
  rw [mul_left_comm (ENNReal.ofReal t), ← mul_assoc (ENNReal.ofReal t),
    ← ENNReal.ofReal_mul ht.le, mul_inv_cancel₀ ht.ne', ENNReal.ofReal_one,one_mul,
    errorMass,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono; intro x
  dsimp only
  rw [he,Real.enorm_eq_ofReal_abs,abs_mul,abs_of_nonneg (sq_nonneg _),devSq,
    ← ENNReal.ofReal_mul (weight2_pos x).le, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [mul_comm,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (quad_bound _ _ _ _) (sq_nonneg _)

end P23081.V3

