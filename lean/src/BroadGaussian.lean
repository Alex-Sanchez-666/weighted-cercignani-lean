import CenteredJump
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

def broad (N : ℕ) (R : ℝ) (v : Vel d) :=
  ENNReal.ofReal (2048*exp 1*gaussCoeff N * exp (-(R^2)/512) * exp (-(1/16)*‖v‖^2))
@[fun_prop] theorem broad_meas (N : ℕ) (R : ℝ) : Measurable (broad (d:=d) N R) := by
  unfold broad; fun_prop

def broadRate (d N : ℕ) (R : ℝ) :=
  ENNReal.ofReal ((2048*exp 1*gaussCoeff N) * exp (-(R^2)/512) * (π/(1/16))^((d:ℝ)/2))

theorem broad_total [NeZero d] (N : ℕ) (R : ℝ) :
    (∫⁻ v : Vel d, broad N R v) = broadRate d N R := by
  have hi := (gauss_int (d:=d) (by norm_num : (0:ℝ)<1/16)).const_mul
    ((2048*exp 1*gaussCoeff N) * exp (-(R^2)/512))
  unfold broad broadRate
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall fun v => by dsimp [gaussCoeff]; positivity),
    integral_const_mul, GaussianFourier.integral_rexp_neg_mul_sq_norm (by norm_num)]
  simp only [Vel,finrank_euclideanSpace_fin]

theorem broad_decay (d N : ℕ) : Tendsto (broadRate d N) atTop (𝓝 0) := by
  have ht : Tendsto (fun x : ℝ => exp (-(x^2)/512)) atTop (𝓝 0) := by
    simp_rw [neg_div]
    apply Real.tendsto_exp_neg_atTop_nhds_zero.comp
    exact (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_div_const (by norm_num)
  have he := (ht.const_mul ((2048*exp 1*gaussCoeff N))).mul_const ((π/(1/16))^((d:ℝ)/2))
  simp only [mul_zero,zero_mul] at he
  simpa only [comp_def,ENNReal.ofReal_zero] using (ENNReal.continuous_ofReal.tendsto 0).comp he


lemma surcharge_exp {t c x : ℝ} (hc : c ≤ 1/2048) (ht : 0 ≤ t) (hb : t ≤ 64*x^2) :
    surcharge c t ≤ 2048 * exp 1 * exp (x^2/16) := by
  have hh : t ≤ 2048*exp (t/2048) := by linarith [Real.add_one_le_exp (t/2048)]
  refine (mul_le_mul_of_nonneg_right hh (exp_pos (1+c*t)).le).trans ?_
  rw [mul_assoc,← exp_add,mul_assoc,← exp_add]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [Real.exp_le_exp]
  nlinarith [mul_le_mul_of_nonneg_right hc ht]

theorem broaden {c t R : ℝ} (hc : c ≤ 1/2048) (ht : 0 ≤ t) (N : ℕ)
    (v : Vel d) (hb : t ≤ 64*‖v‖^2) :
    ENNReal.ofReal (surcharge c t) * residual N R v ≤ broad N R v := by
  rw [residual,← ENNReal.ofReal_mul (by unfold surcharge; positivity),broad]
  apply ENNReal.ofReal_le_ofReal
  refine (mul_le_mul_of_nonneg_right (surcharge_exp hc ht hb) (by unfold gaussCoeff; positivity)).trans ?_
  have he : exp (‖v‖^2 / 16) * exp (-(1/8)*‖v‖^2) = exp (-(1/16)*‖v‖^2) :=
    by rw [← exp_add]; congr 1; ring
  rw [← he]
  exact le_of_eq (by ring)

end P23081.V3

