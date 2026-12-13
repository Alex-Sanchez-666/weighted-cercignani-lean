import MarginalRate
open MeasureTheory InformationTheory Real Set Filter
namespace P23081
variable {h : R3 → ℝ} {T e A B t d θ : ℝ} {f : GasField}
    {F G : Cloud → Cloud} {q : GasState → ℝ}

theorem CloudWindow.movingKL (hw : CloudWindow h T e A B f) (hp : GasProfile h)
    (ht : t ∈ Icc 0 T) (hd : d ∈ Ioc 0 1) (hq : θ ∈ Ioc 0 1)
    (hf : MeasurePreserving F (sectorVolume d) (sectorVolume d))
    (hg : Measurable G) (hinv : ∀ᵐ x ∂sectorVolume d, G (F x) = x)
    (h1 : FirstIntensity d ((initialEnsemble h e d).map F) q)
    (hb : ReadoutApproximation f t (d^θ) q) (hn : (∫ z, gasSection f t z) = 1) :
    klDiv ((initialEnsemble h e d).map F) (poissonCloud (d^2)⁻¹ (profileLaw (gasSection f t))) ≠ ⊤ := by
  haveI := hw.prepared hp
  let P := initialEnsemble h e d
  haveI : IsProbabilityMeasure P := cloudProb _ (hardNormalized (by positivity) d)
  haveI : IsProbabilityMeasure (P.map F) :=
    ⟨by rw [Measure.map_apply hf.measurable MeasurableSet.univ,preimage_univ,measure_univ]⟩
  obtain ⟨w,hm,he,hi⟩ := hw.initialDensity hp hd.1 (hw.initialIntensity hp hd.1 (initialSmall hd))
    (hw.initialReadout hp hd hq)
  have hu := transportLikelihood hf.measurable hg hinv hm he
  rw [hf.map_eq] at hu
  have ha : P ≪ sectorVolume d := by unfold P; rw [he]; exact withDensity_absolutelyContinuous _ _
  have hj : (fun x => log (w x).toReal) =ᵐ[P] (fun x => log ((w ∘ G) x).toReal) ∘ F := by
    filter_upwards [ha.ae_le hinv] with x hx
    simp [hx]
  have hl := (integrable_map_measure (hm.comp hg).ennreal_toReal.log.aestronglyMeasurable
    hf.measurable.aemeasurable).mpr (hi.congr hj)
  have hs := particleSumMeas (a := fun z => log (gasSection f t z)) (hw.mild.sectionMeas t).log
  have hi' := (h1 _ (hw.mild.sectionMeas t).log (hw.crossInt ht hb.meas hb.nonneg hb.momentInt)).1
  have ht' : ∀ z, 0 < gasSection f t z := fun _ => hw.mild.strictPos hw.time hw.small ht _ _
  rw [← kineticReference (u := gasSection f t) d (hw.mild.sectionMeas t) ht' (hw.sectionInt ht)]
  haveI : IsProbabilityMeasure (tiltRef (sectorVolume d) (particleSum fun z => log (gasSection f t z))) := hw.referenceProb ht hn d
  have hc : P.map F ≪ sectorVolume d := by unfold P; rw [hu]; exact withDensity_absolutelyContinuous _ _
  have hd' : P.map F ≪ kineticRef (sectorVolume d) (gasSection f t) :=
    (changeAC hs.exp.ennreal_ofReal hc).mpr (Eventually.of_forall fun _ =>
      (ENNReal.ofReal_pos.mpr (exp_pos _)).ne')
  refine klDiv_ne_top_iff.mpr ⟨hd',?_⟩
  exact (tiltInfo (hm.comp hg) hs hu hl hi').1
end P23081
