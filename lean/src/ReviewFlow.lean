import ReviewSampler
open MeasureTheory Real Set Filter Topology InformationTheory
open scoped ContDiff
namespace P23081
variable {P Q : Measure Cloud} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

theorem flowKL {d t : ℝ} (hd : 0 < d) (ht : 0 ≤ t) (ha : P ≪ Q)
    (hb : Q ≪ sectorVolume d) :
    klDiv (P.map (fun z => evolve d z t)) (Q.map (fun z => evolve d z t)) = klDiv P Q := by
  let F := fun z => evolve d z t
  have hf : Measurable F := evolveAt d t
  haveI := Measure.isProbabilityMeasure_map (μ := P) hf.aemeasurable
  haveI := Measure.isProbabilityMeasure_map (μ := Q) hf.aemeasurable
  have he := hb.ae_le (evolveLeftInverse hd ht)
  have hm := (Measure.measurable_rnDeriv P Q).comp (rewindMeas d t)
  have hu : (P.map F).rnDeriv (Q.map F) =ᵐ[Q.map F] P.rnDeriv Q ∘ rewind d t := by
    rw [transportLikelihood hf (rewindMeas d t) he (Measure.measurable_rnDeriv P Q)
      (Measure.withDensity_rnDeriv_eq P Q ha).symm]
    exact Measure.rnDeriv_withDensity _ hm
  change klDiv (P.map F) (Q.map F) = _
  rw [klDiv_eq_lintegral_klFun,klDiv_eq_lintegral_klFun,if_pos ha,if_pos (ha.map hf),
    lintegral_map _ hf]
  · apply lintegral_congr_ae
    filter_upwards [ae_of_ae_map hf.aemeasurable hu,he] with z hz hz'
    simp only [Function.comp_apply] at hz
    rw [hz,show rewind d t (F z) = z from hz']
  fun_prop

variable {h : R3 → ℝ} {T e A B d t : ℝ} {f : GasField}

theorem CloudWindow.forgetPhysical (hw : CloudWindow h T e A B f) (hp : GasProfile h)
    (hd : 0 < d) (ht : 0 ≤ t) :
    let F := fun z => evolve d z t
    let P := (initialEnsemble h e d).map F
    let Q := (initialEnsemble h 0 d).map F
    klDiv (P.map forgetLabels) (Q.map forgetLabels) = klDiv P Q := by
  obtain ⟨K,hr⟩ := referenceWindow hp hw.time
  haveI := hw.prepared hp
  haveI := hr.prepared hp
  haveI : IsProbabilityMeasure (initialEnsemble h e d) := cloudProb _ (hardNormalized (by positivity) d)
  haveI : IsProbabilityMeasure (initialEnsemble h 0 d) := cloudProb _ (hardNormalized (by positivity) d)
  haveI := Measure.isProbabilityMeasure_map (μ := initialEnsemble h e d) (evolveAt d t).aemeasurable
  haveI := Measure.isProbabilityMeasure_map (μ := initialEnsemble h 0 d) (evolveAt d t).aemeasurable
  exact sufficientKL ((hw.startMeas d).comp (rewindMeas d t))
    ((hr.startMeas d).comp (rewindMeas d t))
    (fun z u hu => startSnapshot hd f (rewindSnapshotEq hd t z u hu))
    (fun z u hu => startSnapshot hd freeCloud (rewindSnapshotEq hd t z u hu))
    (hw.physicalLaw hp hd ht) (hr.physicalLaw hp hd ht)
end P23081
