import ClipInversion
open MeasureTheory Real Set Filter Topology
namespace P23081
variable {X : Type*} [MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P]
    {Z : X → ℝ}

omit [IsProbabilityMeasure P] in
theorem tiltDom (hi : Integrable (fun x => exp (Z x/2)) P)
    (hb : (∫ x, exp (Z x/2) ∂P) ≤ 1) (t : ℝ) : ‖tiltMean P Z t‖ ≤ 1 :=
  (norm_integral_le_of_norm_le hi (Eventually.of_forall fun x => (halfNorm t (Z x)).le)).trans hb

theorem riskFourier (hz : Measurable Z) (hi : Integrable (fun x => exp (Z x/2)) P) :
    Integrable (fun t => kernelFT t * tiltMean P Z (frequency t)) ∧
    (↑(∫ x, clipExp (Z x) ∂P):ℂ) = ∫ t, kernelFT t * tiltMean P Z (frequency t) := by
  let f := fun (x : X) (t : ℝ) => kernelFT t * Complex.exp (halfLine (frequency t) * Z x)
  have hj : Integrable (Function.uncurry f) (P.prod volume) := by
    apply (hi.mul_prod kernelInt.norm).mono'
    · apply Measurable.aestronglyMeasurable
      unfold Function.uncurry f kernelFT halfLine frequency
      fun_prop
    filter_upwards with z
    simp only [Function.uncurry,f,norm_mul,halfNorm]
    exact le_of_eq (mul_comm _ _)
  have he (t : ℝ) : (∫ x, f x t ∂P) = kernelFT t * tiltMean P Z (frequency t) :=
    integral_const_mul _ _
  constructor
  · simp_rw [← he]
    exact hj.integral_prod_right
  rw [← integral_complex_ofReal]
  simp_rw [← he,← integral_integral_swap hj]
  exact integral_congr_ae (Eventually.of_forall fun x => clipInversion (Z x))
end P23081
