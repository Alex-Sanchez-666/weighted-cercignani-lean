import CountObservables
open MeasureTheory Real Set Filter Topology
namespace P23081

noncomputable def initialLaw (d : ℝ) (Q : Measure R3) :=
  ensemble (hardCenters (d^2)⁻¹ d) Q

instance initialProb (d : ℝ) (Q : Measure R3) [IsProbabilityMeasure Q] :
    IsProbabilityMeasure (initialLaw d Q) :=
  cloudProb _ (hardNormalized (by positivity : 0 ≤ (d^2)⁻¹) d)

theorem scaledMean {d : ℝ} (hd : 0 < d) :
    1 - excludedCoeff*d ≤ d^2 * meanN (d^2)⁻¹ d ∧ d^2 * meanN (d^2)⁻¹ d ≤ 1 := by
  obtain ⟨hl,hu⟩ := meanBounds (by positivity : 0 ≤ (d^2)⁻¹) hd.le
  constructor
  · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hl (sq_nonneg d))
    field_simp
  · exact (mul_le_mul_of_nonneg_left hu (sq_nonneg d)).trans_eq
      (mul_inv_cancel₀ (by positivity))

variable (Q : Measure R3) [IsProbabilityMeasure Q]

theorem initialMean {d : ℝ} (hd : 0 < d) :
    (∫ z, count z ∂initialLaw d Q) = meanN (d^2)⁻¹ d := by
  have ha : 0 ≤ (d^2)⁻¹ := by positivity
  letI := hardFinite ha d
  exact cloudCount (countFinite ha d Q)

theorem initialMSE {d : ℝ} (hd : 0 < d) :
    Integrable (fun z => (d^2 * count z - 1)^2) (initialLaw d Q) ∧
    (∫ z, (d^2 * count z - 1)^2 ∂initialLaw d Q) ≤ d^2 + excludedCoeff*d := by
  have ha : 0 ≤ (d^2)⁻¹ := by positivity
  have hi : Integrable (fun z => d^2 * count z) (initialLaw d Q) :=
    (countFinite ha d Q).const_mul _
  have hj : Integrable (fun z => (d^2 * count z)^2) (initialLaw d Q) := by
    simp_rw [mul_pow]
    exact (countSquare Q ha hd.le).1.const_mul _
  constructor
  · simp_rw [show ∀ x : ℝ, (x-1)^2 = x^2 - 2*x + 1 by intro x; ring]
    exact (hj.sub (hi.const_mul 2)).add (integrable_const _)
  rw [mseExpand hi hj,integral_const_mul,initialMean Q hd]
  simp_rw [mul_pow]
  rw [integral_const_mul]
  have he : (∫ z, count z ^ 2 ∂initialLaw d Q) = secondN (d^2)⁻¹ d := (countSquare Q ha hd.le).2
  rw [he]
  have ht := mul_le_mul_of_nonneg_left (secondBounds ha hd.le).2 (sq_nonneg (d^2))
  rw [← mul_assoc,show (d^2)^2 * (d^2)⁻¹ = d^2 by field_simp] at ht
  linarith [(scaledMean hd).1]

theorem initialConcentration (q : ℝ → Measure R3) [∀ d, IsProbabilityMeasure (q d)] :
    Tendsto (fun d : ℝ => ∫ z, (d^2 * count z - 1)^2 ∂initialLaw d (q d)) (𝓝[>] 0) (𝓝 0) := by
  have ht : Tendsto (fun d : ℝ => d^2 + excludedCoeff*d) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun d : ℝ => d^2 + excludedCoeff*d) := by fun_prop
    simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · exact Eventually.of_forall fun d => integral_nonneg fun z => sq_nonneg _
  filter_upwards [self_mem_nhdsWithin] with d hd
  exact (initialMSE (q d) hd).2
end P23081
