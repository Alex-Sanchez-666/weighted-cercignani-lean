import FiniteMarginal
open MeasureTheory InformationTheory Real Set Filter
namespace P23081
variable {h : R3 → ℝ} {T e A B t d : ℝ} {f : GasField}

theorem CloudWindow.physicalBest (hw : CloudWindow h T e A B f) (hp : GasProfile h)
    (ht : t ∈ Icc 0 T) (hd : d ∈ Ioc 0 1) :
    let P := (initialEnsemble h e d).map (fun z => evolve d z t)
    let π₀ := countLaw (d^2)⁻¹ d
    let n := meanN (d^2)⁻¹ d
    let u := normalizedOne (firstSeries f d t)
    samplerInf P π₀ ≠ ⊤ ∧
    (∀ g : SamplerProfile, klDiv P (g.cloud π₀) = samplerInf P π₀ ↔ g.val =ᵐ[volume] u) ∧
    informationCost d P (gasSection f t) =
      d^2*(klDiv π₀ (poissonLaw (d^2)⁻¹)).toReal +
      d^2*n*((samplingCost P π₀ n).toReal +
        (klDiv (profileLaw u) (profileLaw (gasSection f t))).toReal) := by
  let F := fun z => evolve d z t
  let q := firstSeries f d t
  have hf := evolvePreserving hd.1 ht.1
  have hg := rewindMeas d t
  have hinv := evolveLeftInverse hd.1 ht.1
  have h1 := hw.seriesFirst hp hd.1 ht.1
  have hc : ∀ᵐ z ∂initialEnsemble h e d, (F z).1 = z.1 := Eventually.of_forall fun _ => rfl
  have hn := hw.unitMass hp ht
  obtain ⟨hv,hb⟩ := hw.seriesMoment hp ht hd
  obtain ⟨L,hl,hu⟩ := hw.firstCeiling hd.1 ht.1
  have hpos (z) : 0 ≤ q z := ENNReal.toReal_nonneg
  have hi := (hw.firstSeriesInt hp hd.1 ht.1).2
  have hfin := hw.finiteMarginal ht hn hl hb hpos hu hv
  haveI := hw.prepared hp
  haveI : IsProbabilityMeasure (initialEnsemble h e d) := cloudProb _ (hardNormalized (by positivity) d)
  haveI : IsProbabilityMeasure ((initialEnsemble h e d).map F) :=
    ⟨by rw [Measure.map_apply hf.measurable MeasurableSet.univ,preimage_univ,measure_univ]⟩
  let b : SamplerProfile := ⟨gasSection f t,hw.mild.sectionMeas t,
    fun _ => hw.mild.nonneg t ht _ _,hw.sectionInt ht,hn⟩
  let u : SamplerProfile := ⟨normalizedOne q,hb.meas.div_const _,
    fun x => div_nonneg (hpos x) hv.le,hi.div_const _,by unfold normalizedOne; rw [integral_div,div_self hv.ne']⟩
  have hh := h1.pooling hd.1 hb.meas hpos hi hv
  have he : (∫ z, count z ∂(initialEnsemble h e d).map F) = meanN (d^2)⁻¹ d := by
    have hm : Measurable count := cloudMeas fun n => by change Measurable (fun _ : Sector n => (n:ℝ)); exact measurable_const
    rw [integral_map hf.measurable.aemeasurable hm.aestronglyMeasurable]
    refine (integral_congr_ae ?_).trans (initialMean (preparation (perturb h e)) hd.1)
    exact hc.mono fun z hz => congrArg Nat.cast hz
  rw [he] at hh
  exact threeWay (b := b) (u := u) hd (mappedCountLaw _ hf.measurable hc) hh
    (fun _ => hw.mild.strictPos hw.time hw.small ht _ _) (hw.movingFiniteEntropy hp ht hd hf hg hinv h1 hb hn)
    hfin
end P23081
