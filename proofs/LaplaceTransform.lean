import TiltLimit
import Mathlib.Analysis.Fourier.Inversion
open MeasureTheory Real Set Filter Topology
open scoped FourierTransform
namespace P23081

noncomputable def laplaceShape (x : ℝ) : ℂ := Complex.exp (↑(-|x|/2:ℝ))
noncomputable def frequency (t : ℝ) := 2*π*t
noncomputable def kernelFT (t : ℝ) : ℂ := ↑((1/4+(frequency t)^2:ℝ)⁻¹)

theorem shapeInt : Integrable laplaceShape := by
  have he : Integrable (fun x : ℝ => exp (-|x|/2)) := by
    rw [← integrableOn_univ,← (show Iic (0:ℝ) ∪ Ioi 0 = univ from Iic_union_Ioi)]
    apply IntegrableOn.union
    · apply (integrableOn_exp_mul_Iic (by norm_num : (0:ℝ) < 1/2) 0).congr_fun _ measurableSet_Iic
      intro x hx
      dsimp only
      rw [abs_of_nonpos (show x ≤ 0 from hx)]
      ring_nf
    apply (integrableOn_exp_mul_Ioi (by norm_num : (-1:ℝ)/2 < 0) 0).congr_fun _ measurableSet_Ioi
    intro x hx
    dsimp only
    rw [abs_of_pos (show 0 < x from hx)]
    ring_nf
  unfold laplaceShape
  simp_rw [← Complex.ofReal_exp]
  exact he.ofReal

theorem halfFractions (u : ℝ) :
    (1:ℂ)/(1/2 - u*Complex.I) + (-1)/(-1/2 - u*Complex.I) =
      ↑((1/4+u^2:ℝ)⁻¹) := by
  have h₁ : (1/2 - u*Complex.I:ℂ) ≠ 0 := by
    intro h; have := congrArg Complex.re h; norm_num at this
  have h₂ : (-1/2 - u*Complex.I:ℂ) ≠ 0 := by
    intro h; have := congrArg Complex.re h; norm_num at this
  have ht : (1/4+(u:ℂ)^2) ≠ 0 := by
    have h := Complex.ofReal_ne_zero.mpr (by positivity : (1/4+u^2:ℝ) ≠ 0)
    push_cast at h
    exact h
  push_cast
  rw [div_add_div _ _ h₁ h₂,← one_div,div_eq_div_iff (mul_ne_zero h₁ h₂) ht]
  ring_nf
  simp [Complex.I_sq,sub_eq_add_neg]

theorem shapeTransform (t : ℝ) : 𝓕 laplaceShape t = kernelFT t := by
  let f := fun x : ℝ => Complex.exp (↑(-2 * π * x * t) * Complex.I) * laplaceShape x
  have hi : Integrable f := by
    apply shapeInt.norm.mono'
    · unfold f laplaceShape; fun_prop
    filter_upwards with x
    simp [f,Complex.norm_exp]
  rw [Real.fourierIntegral_real_eq_integral_exp_smul]
  change (∫ x, f x) = _
  rw [← integral_add_compl measurableSet_Iic hi (s := Iic 0),compl_Iic]
  have hl : ∀ x ∈ Iic (0:ℝ), f x = Complex.exp ((1/2-frequency t * Complex.I)*x) := by
    intro x hx
    unfold f laplaceShape frequency
    rw [← Complex.exp_add,abs_of_nonpos (show x ≤ 0 from hx)]
    push_cast
    ring_nf
  have hr : ∀ x ∈ Ioi (0:ℝ), f x = Complex.exp ((-1/2-frequency t * Complex.I)*x) := by
    intro x hx
    unfold f laplaceShape frequency
    rw [← Complex.exp_add,abs_of_pos (show 0 < x from hx)]
    push_cast
    ring_nf
  rw [setIntegral_congr_fun measurableSet_Iic hl,setIntegral_congr_fun measurableSet_Ioi hr,
    integral_exp_mul_complex_Iic (by norm_num),integral_exp_mul_complex_Ioi (by norm_num)]
  simp only [Complex.ofReal_zero,mul_zero,Complex.exp_zero]
  exact halfFractions _
end P23081
