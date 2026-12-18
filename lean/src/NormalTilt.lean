import RiskFourier
open MeasureTheory Real ProbabilityTheory Set Filter Topology
namespace P23081
noncomputable def gaussianShift (s u : ℝ) := s*u-s^2/2

theorem normalRoot (s : ℝ) :
    Integrable (fun u => exp (gaussianShift s u/2)) (gaussianReal 0 1) := by
  have h := (integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (s/2)).mul_const (exp (-(s^2/4)))
  convert h using 1
  ext u
  rw [← Real.exp_add]
  unfold gaussianShift
  ring_nf

theorem normalTilt (s t : ℝ) :
    tiltMean (gaussianReal 0 1) (gaussianShift s) t =
      ↑(exp (-(1/4+t^2)*s^2/2)) := by
  let z := halfLine t
  have h := complexMGF_id_gaussianReal (μ := 0) (v := 1) (z*s)
  unfold complexMGF at h
  simp only [id_eq,Complex.ofReal_zero,mul_zero,NNReal.coe_one,Complex.ofReal_one,one_mul,zero_add] at h
  calc
    _ = Complex.exp (-(z*s^2/2)) * ∫ u : ℝ, Complex.exp (z*s*u) ∂gaussianReal 0 1 := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with u
      rw [← Complex.exp_add]
      unfold gaussianShift z
      push_cast
      ring_nf
    _ = _ := by
      rw [h,← Complex.exp_add,Complex.ofReal_exp]
      congr 1
      have ht := halfCoeff t (s^2)
      unfold exponent at ht
      push_cast at ht ⊢
      unfold z
      linear_combination ht

theorem matchNormal {I : ℝ} (hi : 0 ≤ I) (τ t : ℝ) :
    (↑(exp (-exponent t I*τ^2)):ℂ) =
      tiltMean (gaussianReal 0 1) (gaussianShift (τ*√I)) t := by
  rw [normalTilt,mul_pow,Real.sq_sqrt hi]
  unfold exponent
  ring_nf
end P23081
