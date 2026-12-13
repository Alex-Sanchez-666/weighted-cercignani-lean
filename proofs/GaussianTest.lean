import Bayes
import Mathlib.Probability.Distributions.Gaussian.Real
open MeasureTheory ProbabilityTheory Set Real
namespace P23081
noncomputable def normalCDF (x : ℝ) := ∫ u in Iic x, gaussianPDFReal 0 1 u

theorem tiltIdentity (s x : ℝ) :
    gaussianPDFReal 0 1 x * exp (s*x-s^2/2) = gaussianPDFReal 0 1 (x-s) := by
  simp only [gaussianPDFReal_def,NNReal.coe_one,sub_zero,mul_assoc,← exp_add]
  ring_nf

theorem reflectPDF (x : ℝ) : gaussianPDFReal 0 1 x = gaussianPDFReal 0 1 (-x) := by
  simp [gaussianPDFReal_def]

theorem gaussianTest {s : ℝ} (hs : 0 ≤ s) :
    (∫ u, clipExp (s*u-s^2/2) ∂gaussianReal 0 1)/2 = normalCDF (-s/2) := by
  let f := gaussianPDFReal 0 1
  let a := -s/2
  have he (x : ℝ) : f x * clipExp (s*x-s^2/2) =
      (Iic a).indicator f (x-s) + (Iio a).indicator f (-x) := by
    by_cases h : x ≤ s/2
    · have h₁ : x-s ∈ Iic a := show _ ≤ -s/2 by linarith
      have h₂ : -x ∉ Iio a := show ¬ _ < -s/2 by linarith
      have hl : exp (s*x-s^2/2) ≤ 1 := exp_le_one_iff.mpr (by nlinarith)
      rw [indicator_of_mem h₁,indicator_of_notMem h₂,add_zero,clipExp,min_eq_right hl]
      exact tiltIdentity s x
    · have h₁ : x-s ∉ Iic a := show ¬ _ ≤ -s/2 by linarith
      have h₂ : -x ∈ Iio a := show _ < -s/2 by linarith
      have hl : 1 ≤ exp (s*x-s^2/2) := one_le_exp_iff.mpr (by nlinarith)
      rw [indicator_of_notMem h₁,indicator_of_mem h₂,zero_add,clipExp,min_eq_left hl,mul_one]
      exact reflectPDF x
  have hi : Integrable f := integrable_gaussianPDFReal _ _
  have h₁ := (hi.indicator (measurableSet_Iic (a := a))).comp_sub_right s
  have h₂ := (hi.indicator (measurableSet_Iio (a := a))).comp_neg
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [smul_eq_mul]
  change (∫ x, f x * clipExp (s*x-s^2/2))/2 = _
  simp_rw [he]
  rw [integral_add h₁ h₂,integral_sub_right_eq_self,integral_neg_eq_self,
    integral_indicator measurableSet_Iic,integral_indicator measurableSet_Iio,
    setIntegral_congr_set (Iio_ae_eq_Iic' (measure_singleton a))]
  change (normalCDF a + normalCDF a)/2 = normalCDF a
  ring
end P23081
