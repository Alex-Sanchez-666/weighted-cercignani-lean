import LaplaceTransform
open MeasureTheory Real Set Filter Topology
open scoped FourierTransform
namespace P23081

theorem kernelInt : Integrable kernelFT := by
  let b := min (1/4:ℝ) ((2*π)^2)
  have hb : 0 < b := by unfold b; positivity
  apply (integrable_inv_one_add_sq.const_mul b⁻¹).mono'
  · apply Measurable.aestronglyMeasurable
    unfold kernelFT frequency
    fun_prop
  filter_upwards with t
  unfold kernelFT frequency
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity),← mul_inv]
  apply (inv_anti₀ (by positivity : 0 < b*(1+t^2)))
  nlinarith [show b ≤ 1/4 from min_le_left _ _,
      mul_le_mul_of_nonneg_right (show b ≤ (2*π)^2 from min_le_right _ _) (sq_nonneg t)]

theorem clipShape (y : ℝ) : (clipExp y:ℂ) = Complex.exp (↑(y/2:ℝ)) * laplaceShape y := by
  rw [laplaceShape,← Complex.exp_add,← Complex.ofReal_add,← Complex.ofReal_exp]
  rcases le_total y 0 with h|h
  · rw [abs_of_nonpos h,show y/2 + - -y/2 = y by ring,clipExp,min_eq_right (exp_le_one_iff.mpr h)]
  rw [abs_of_nonneg h,show y/2 + -y/2 = 0 by ring,clipExp,min_eq_left (one_le_exp_iff.mpr h),exp_zero]

theorem clipInversion (y : ℝ) :
    (clipExp y:ℂ) = ∫ t, kernelFT t * Complex.exp (halfLine (frequency t) * y) := by
  have hc : Continuous laplaceShape := by unfold laplaceShape; fun_prop
  have he : 𝓕 laplaceShape = kernelFT := funext shapeTransform
  have hi := hc.fourier_inversion shapeInt (he.symm ▸ kernelInt)
  rw [he] at hi
  rw [clipShape,← hi,Real.fourierIntegralInv_eq',← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  rw [smul_eq_mul,← mul_assoc,← Complex.exp_add]
  simp only [show inner ℝ t y = y*t from rfl,halfLine,frequency]
  push_cast
  rw [mul_comm _ (kernelFT t)]
  congr 2
  ring
end P23081
