import SeriesMoment
open MeasureTheory InformationTheory Real Set Filter
namespace P23081
variable {h : R3 → ℝ} {T e A B t d L η : ℝ} {f : GasField} {q : GasState → ℝ}

theorem CloudWindow.finiteMarginal (hw : CloudWindow h T e A B f) (ht : t ∈ Icc 0 T)
    (hm : (∫ z, gasSection f t z) = 1) (hl : 1 ≤ L)
    (ha : ReadoutApproximation f t η q) (hn : ∀ z, 0 ≤ q z) (hu : ∀ᵐ z, q z ≤ L)
    (hv : 0 < (∫ z, q z)) :
    klDiv (profileLaw (normalizedOne q)) (profileLaw (gasSection f t)) ≠ ⊤ := by
  have hi : Integrable q := ha.momentInt.mono' ha.meas.aestronglyMeasurable
    (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs,abs_of_nonneg (hn z)]
      exact le_mul_of_one_le_left (hn z) (weightOne _ _))
  have hp : ∀ z, 0 < gasSection f t z := fun _ => hw.mild.strictPos hw.time hw.small ht _ _
  have hx : WeightedSample volume q (gasSection f t) (gasWeight t) :=
    ⟨hn,hp,weightOne t,hi,hw.sectionInt ht,hm,ha.momentInt,hw.weightInt ht,ha.moment⟩
  have hc : 1 ≤ 1+log L+gasLogConst := by linarith [log_nonneg hl,gasLogConstPos]
  have hr : ∀ᵐ z, gasSection f t z < q z → log (q z/gasSection f t z) ≤
      (1+log L+gasLogConst)*gasWeight t z := by
    filter_upwards [hu] with z hz
    intro he
    have hqz := (hp z).trans he
    rw [log_div hqz.ne' (hp z).ne']
    linarith [log_le_log hqz hz,(abs_le.mp (hw.logBound ht z)).1,weightOne t z,
      mul_le_mul_of_nonneg_left (weightOne t z) (log_nonneg hl)]
  have hj := (normalizedLogIntegral hn hp hi hx.bInt hv rfl hm (hx.gap hc hr).1).1
  haveI : IsProbabilityMeasure (densityLaw volume (gasSection f t)) :=
    densityProbability (fun z => (hp z).le) hx.bInt hm
  have hh (z) : 0 ≤ normalizedOne q z := div_nonneg (hn z) hv.le
  haveI : IsProbabilityMeasure (densityLaw volume (normalizedOne q)) :=
    densityProbability hh (hi.div_const _) (by unfold normalizedOne; rw [integral_div,div_self hv.ne'])
  obtain ⟨hac,hit,_⟩ := densityInformation hh hp (ha.meas.div_const _) (hw.mild.sectionMeas t) hj
  exact klDiv_ne_top_iff.mpr ⟨hac,hit⟩

variable {h : R3 → ℝ} {T e A B t d θ : ℝ} {f : GasField}
    {F G : Cloud → Cloud} {q : GasState → ℝ}

theorem CloudWindow.movingFiniteEntropy (hw : CloudWindow h T e A B f) (hp : GasProfile h)
    (ht : t ∈ Icc 0 T) (hd : d ∈ Ioc 0 1) 
    (hf : MeasurePreserving F (sectorVolume d) (sectorVolume d))
    (hg : Measurable G) (hinv : ∀ᵐ x ∂sectorVolume d, G (F x) = x)
    (h1 : FirstIntensity d ((initialEnsemble h e d).map F) q)
    (hb : ReadoutApproximation f t η q) (hn : (∫ z, gasSection f t z) = 1) :
    klDiv ((initialEnsemble h e d).map F) (poissonCloud (d^2)⁻¹ (profileLaw (gasSection f t))) ≠ ⊤ := by
  haveI := hw.prepared hp
  let P := initialEnsemble h e d
  haveI : IsProbabilityMeasure P := cloudProb _ (hardNormalized (by positivity) d)
  haveI : IsProbabilityMeasure (P.map F) :=
    ⟨by rw [Measure.map_apply hf.measurable MeasurableSet.univ,preimage_univ,measure_univ]⟩
  obtain ⟨w,hm,he,hi⟩ := hw.initialDensity hp hd.1 (hw.initialIntensity hp hd.1 (initialSmall hd))
    (hw.initialReadout hp hd (show (1:ℝ) ∈ Ioc 0 1 by simp))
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
