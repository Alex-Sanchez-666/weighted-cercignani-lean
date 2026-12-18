import SmoothDual
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

lemma weight2_add (v w : Vel d) (t : ℝ) :
    weight2 (w+t • v) ≤ (2*(1+t^2))*weight2 v*weight2 w := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le w (t • v)) 2
  have h' : (‖w‖+‖t • v‖)^2 ≤ 2*‖w‖^2+2*‖t • v‖^2 := by nlinarith [sq_nonneg (‖w‖-‖t • v‖)]
  simp only [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs] at h'
  rw [norm_smul,Real.norm_eq_abs] at h
  have hm := weight2_pos v
  have hw := weight2_pos w
  unfold weight2 at *
  refine (add_le_add (le_refl 1) (h.trans h')).trans ?_
  ring_nf
  nlinarith [sq_nonneg t,sq_nonneg ‖v‖,sq_nonneg (t*‖w‖),
    sq_nonneg (‖v‖*‖w‖),sq_nonneg (t*‖v‖*‖w‖)]

lemma pair_quad_int [NeZero d] {f : Vel d → ℝ} (hm : Measurable f) (hf : FiniteTwo f)
    (t a : ℝ) (b : Vel d) (c : ℝ) : Integrable (pairTest t f (quad a b c)) := by
  have hi : Integrable (fun v => f v * weight2 v) := hf
  have hj : Integrable (fun v : Vel d => maxwell v * weight2 v) := M_finite
  refine ((hi.norm.mul_prod hj.norm).const_mul ((|a|+‖b‖+|c|)*(2*(1+t^2)))).mono' ?_ ?_
  · apply Measurable.aestronglyMeasurable
    unfold pairTest; fun_prop
  filter_upwards with p
  simp only [pairTest,norm_mul,Real.norm_eq_abs,abs_of_pos (weight2_pos _)]
  refine (mul_le_mul_of_nonneg_left ((quad_bound _ _ _ _).trans
    (mul_le_mul_of_nonneg_left (weight2_add _ _ _) (by positivity))) (by positivity)).trans_eq ?_
  ring

lemma quad_affine (t a : ℝ) (b : Vel d) (c : ℝ) (w v : Vel d) :
    quad a b c (w+t • v) =
      quad (quad a b c w) (t • b + (2*c*t) • w) (c*t^2) v := by
  rw [quad,quad,quad,inner_add_right,norm_add_sq_real,norm_smul,Real.norm_eq_abs,
    mul_pow,sq_abs,inner_add_left,real_inner_smul_left,real_inner_smul_left,
    real_inner_smul_right,real_inner_smul_right]
  ring

lemma MomentFree.smooth_test [NeZero d] {f : Vel d → ℝ} (hf : MomentFree f)
    (t a : ℝ) (b : Vel d) (c : ℝ) :
    Integrable (fun x => smoothG t f x * quad a b c x) ∧
      (∫ x, smoothG t f x * quad a b c x) = 0 := by
  have hi := pair_quad_int hf.meas hf.finite t a b c
  obtain ⟨h,h'⟩ := dual_smooth hi
  refine ⟨h,h'.trans ?_⟩
  refine (integral_prod_symm _ hi).trans ?_
  have hz (w : Vel d) : (∫ v, pairTest t f (quad a b c) (v,w)) = 0 := by
    simp only [pairTest,quad_affine,mul_right_comm (f _) (maxwell _),integral_mul_const,
      hf.zero,zero_mul]
  simp only [hz,integral_zero]

end P23081.V3

