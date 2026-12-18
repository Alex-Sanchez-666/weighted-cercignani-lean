import CountFinite
open MeasureTheory Real Set Filter
open scoped ContDiff
namespace P23081

theorem hardInformation {d : ℝ} (hd : 0 < d) {h : R3 → ℝ}
    (hs : ContDiff ℝ ∞ h) (hc : HasCompactSupport h) (hm : (∫ x, M x * h x) = 0)
    {B e : ℝ} (hb : 0 < B) (hh : ∀ x, |h x| ≤ B) (he : 0 < e) (ht : e*B ≤ 1/2) :
    let C := hardCenters (d^2)⁻¹ d
    let P := ensemble C maxwellLaw
    let Q := ensemble C (preparation (perturb h e))
    let N := ∫ z, count z ∂Q
    IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧
    Integrable (logRN Q P) Q ∧ (∫ z, logRN Q P z ∂Q) = N * E 0 (perturb h e) ∧
    |(∫ z, logRN Q P z ∂Q) - N * (e^2 * energy 0 h / 2)| ≤
      N * (e^3 * B * energy 0 h) := by
  have ha : 0 < (d^2)⁻¹ := by positivity
  have hp := smallRatio hs hc hb hh he ht
  have hm' : (∫ x, M x * (perturb h e x-1)) = 0 := by
    simp_rw [show ∀ x, M x * (perturb h e x-1) = e * (M x * h x) by intro x; unfold perturb; ring]
    rw [integral_const_mul,hm,mul_zero]
  letI := preparationProb hp hm'
  letI := hardFinite ha.le d
  have hi := countFinite ha.le d (preparation (perturb h e))
  have hk := initialKL ha.le hp hm' hi
  refine ⟨cloudProb _ (hardNormalized ha.le d),cloudProb _ (hardNormalized ha.le d),hk.1,hk.2,?_⟩
  dsimp only
  rw [integral_congr_ae (actualLikelihood (hardNormalized ha.le d) hp hm')]
  exact cloudCubic hs hc hm hb hh he ht hi
end P23081
