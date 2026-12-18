import Preparation
open MeasureTheory Real Filter Set
namespace P23081
variable {C : Centers} {p : R3 → ℝ} {m L : ℝ}

theorem cloudProb (P : Measure R3) [IsProbabilityMeasure P]
    (hc : (∑' n, C n univ) = 1) : IsProbabilityMeasure (ensemble C P) :=
  ⟨(ensembleMass C).trans hc⟩

theorem cloudLikelihood (hp : RatioClass m L p) (hm : (∫ x, M x * (p x-1)) = 0)
    (C : Centers) :
    ensemble C (preparation p) = (ensemble C maxwellLaw).withDensity
      (fun z => ENNReal.ofReal (exp (cloudZ p z))) := by
  letI := preparationProb hp hm
  exact ensembleLaw C (fun x => hp.lower.trans_le (hp.bounds x).1)
    hp.smooth.continuous.measurable (ratioIntegrable hp) rfl

theorem cloudBayes (hp : RatioClass m L p) (hm : (∫ x, M x * (p x-1)) = 0)
    (hc : (∑' n, C n univ) = 1) :
    bayes (ensemble C maxwellLaw) (ensemble C (preparation p)) =
      (∫ z, clipExp (cloudZ p z) ∂ensemble C maxwellLaw)/2 := by
  letI := preparationProb hp hm
  letI := cloudProb maxwellLaw hc
  letI := cloudProb (preparation p) hc
  have hz := cloudZMeas hp.smooth.continuous.measurable
  have ht : (∫⁻ z, ENNReal.ofReal (exp (cloudZ p z)) ∂ensemble C maxwellLaw) ≠ ⊤ := by
    have hu := measure_ne_top (ensemble C (preparation p)) univ
    rw [cloudLikelihood hp hm,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at hu
    exact hu
  have hi : Integrable (fun z => exp (cloudZ p z)) (ensemble C maxwellLaw) := by
    simpa only [ENNReal.toReal_ofReal (exp_pos _).le] using
      integrable_toReal_of_lintegral_ne_top hz.exp.ennreal_ofReal.aemeasurable ht
  apply likelihoodBayes hz hi
  intro s hs
  rw [Measure.real,cloudLikelihood hp hm,withDensity_apply _ hs,
    ← ofReal_integral_eq_lintegral_ofReal hi.integrableOn
      (Eventually.of_forall fun _ => (exp_pos _).le),
    ENNReal.toReal_ofReal (integral_nonneg fun _ => (exp_pos _).le)]

theorem cloudKL [∀ n, IsFiniteMeasure (C n)] (hp : RatioClass m L p)
    (hm : (∫ x, M x * (p x-1)) = 0) (hi : Integrable count (ensemble C (preparation p))) :
    (∫ z, cloudZ p z ∂ensemble C (preparation p)) =
      (∫ z, count z ∂ensemble C (preparation p)) * E 0 p := by
  letI := preparationProb hp hm
  rw [cloudEntropy hp.smooth.continuous.measurable (logBound hp) hi,prepEntropy hp hm]
end P23081
