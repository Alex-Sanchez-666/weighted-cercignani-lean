import PerturbUpper
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

lemma phi_sqrt_floor {y : ℝ} (hy : 0 ≤ y) : (√y-1)^2 ≤ phi y := by
  rcases hy.eq_or_lt with h|h
  · norm_num [← h,phi]
  have hp := Real.sqrt_pos.mpr h
  have ht := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos hp) hy
  rw [mul_sub,mul_one,Real.log_sqrt hy,
    show y * (√y)⁻¹ = √y by rw [← div_eq_mul_inv,div_eq_iff hp.ne',mul_self_sqrt hy]] at ht
  unfold phi
  nlinarith [Real.sq_sqrt hy]

lemma ratio_floor {y : ℝ} (hy : y ∈ Icc (1/2:ℝ) 2) :
    (y-1)^2 ≤ 9*phi y := by
  have h₀ : 0 ≤ y := by linarith [hy.1]
  have h₁ := Real.sq_sqrt h₀
  have h₂ : (√y+1)^2 ≤ 9 := by nlinarith [hy.2]
  rw [show y-1 = (√y+1)*(√y-1) by nlinarith,mul_pow]
  exact (mul_le_mul_of_nonneg_right h₂ (sq_nonneg _)).trans
    (mul_le_mul_of_nonneg_left (phi_sqrt_floor h₀) (by norm_num))

end P23081.V3

