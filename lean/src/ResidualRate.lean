import ProfileScale
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

def residualRate (d N : ℕ) (R : ℝ) :=
  ENNReal.ofReal (gaussCoeff N * exp (-(R^2)/512) * (π/(1/8))^((d:ℝ)/2))

theorem residual_total [NeZero d] (N : ℕ) (R : ℝ) :
    (∫⁻ v : Vel d, residual N R v) = residualRate d N R := by
  have hi := (gauss_int (d:=d) (by norm_num : (0:ℝ)<1/8)).const_mul
    (gaussCoeff N * exp (-(R^2)/512))
  unfold residual residualRate
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall fun v => by dsimp [gaussCoeff]; positivity),
    integral_const_mul, GaussianFourier.integral_rexp_neg_mul_sq_norm (by norm_num)]
  simp only [Vel,finrank_euclideanSpace_fin]

theorem residual_decay (d N : ℕ) : Tendsto (residualRate d N) atTop (𝓝 0) := by
  have ht : Tendsto (fun x : ℝ => exp (-(x^2)/512)) atTop (𝓝 0) := by
    simp_rw [neg_div]
    apply Real.tendsto_exp_neg_atTop_nhds_zero.comp
    exact (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_div_const (by norm_num)
  have he := (ht.const_mul (gaussCoeff N)).mul_const ((π/(1/8))^((d:ℝ)/2))
  simp only [mul_zero,zero_mul] at he
  simpa only [comp_def,ENNReal.ofReal_zero] using (ENNReal.continuous_ofReal.tendsto 0).comp he

end P23081.V3

