import ExclusionKL
open MeasureTheory Real Filter Set
namespace P23081

theorem actualLikelihood {C : Centers} (hc : (∑' n, C n univ) = 1)
    {m L : ℝ} {p : R3 → ℝ} (hp : RatioClass m L p) (hm : (∫ x, M x * (p x-1)) = 0) :
    let P := ensemble C maxwellLaw
    let Q := ensemble C (preparation p)
    logRN Q P =ᵐ[Q] cloudZ p := by
  letI := cloudProb maxwellLaw hc
  have ht := (cloudZMeas hp.smooth.continuous.measurable).exp.ennreal_ofReal
  dsimp only
  rw [cloudLikelihood hp hm C]
  have hr := Measure.rnDeriv_withDensity (ensemble C maxwellLaw) ht
  filter_upwards [(withDensity_absolutelyContinuous _ _).ae_eq hr] with z hz
  simp only [logRN,hz,ENNReal.toReal_ofReal (exp_pos _).le,Real.log_exp]

theorem initialKL {a d : ℝ} (ha : 0 ≤ a)
    {m L : ℝ} {p : R3 → ℝ} (hp : RatioClass m L p) (hm : (∫ x, M x * (p x-1)) = 0)
    (hi : Integrable count (ensemble (hardCenters a d) (preparation p))) :
    let P := ensemble (hardCenters a d) maxwellLaw
    let Q := ensemble (hardCenters a d) (preparation p)
    Integrable (logRN Q P) Q ∧ (∫ z, logRN Q P z ∂Q) = (∫ z, count z ∂Q) * E 0 p := by
  letI := hardFinite ha d
  have hr := actualLikelihood (hardNormalized ha d) hp hm
  dsimp only at hr ⊢
  constructor
  · apply Integrable.congr _ hr.symm
    apply (hi.mul_const (|log m|+|log L|)).mono' (cloudZMeas hp.smooth.continuous.measurable).aestronglyMeasurable
    filter_upwards with z
    unfold cloudZ logRatio count
    refine (norm_sum_le _ _).trans ?_
    simpa [Real.norm_eq_abs,mul_add] using
      (Finset.sum_le_sum (s := Finset.univ) (fun (i : Fin z.1) _ => logBound hp (z.2.2 i)))
  rw [integral_congr_ae hr,cloudKL hp hm hi]
end P23081
