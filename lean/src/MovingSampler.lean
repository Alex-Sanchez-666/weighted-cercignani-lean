import MovingKL
open MeasureTheory InformationTheory Real Set Filter
namespace P23081
variable {h : R3 → ℝ} {T e A B t d θ L : ℝ} {f : GasField}
    {F G : Cloud → Cloud} {q : GasState → ℝ}

theorem CloudWindow.movingBest (hw : CloudWindow h T e A B f) (hp : GasProfile h)
    (ht : t ∈ Icc 0 T) (hd : d ∈ Ioc 0 1) (hq : θ ∈ Ioc 0 1)
    (hf : MeasurePreserving F (sectorVolume d) (sectorVolume d))
    (hg : Measurable G) (hinv : ∀ᵐ x ∂sectorVolume d, G (F x) = x)
    (hc : ∀ᵐ z ∂initialEnsemble h e d, (F z).1 = z.1)
    (h1 : FirstIntensity d ((initialEnsemble h e d).map F) q)
    (hb : ReadoutApproximation f t (d^θ) q) (hn : (∫ z, gasSection f t z) = 1)
    (hs : 1 ≤ |log d|) (hl : 1 ≤ L) (hk : d^θ ≤ 1/2)
    (hpos : ∀ z, 0 ≤ q z) (hu : ∀ᵐ z, q z ≤ L) :
    let P := (initialEnsemble h e d).map F
    let π₀ := countLaw (d^2)⁻¹ d
    let n := meanN (d^2)⁻¹ d
    let u := normalizedOne q
    samplerInf P π₀ ≠ ⊤ ∧
    (∀ g : SamplerProfile, klDiv P (g.cloud π₀) = samplerInf P π₀ ↔ g.val =ᵐ[volume] u) ∧
    informationCost d P (gasSection f t) =
      d^2*(klDiv π₀ (poissonLaw (d^2)⁻¹)).toReal +
      d^2*n*((samplingCost P π₀ n).toReal +
        (klDiv (profileLaw u) (profileLaw (gasSection f t))).toReal) := by
  haveI := hw.prepared hp
  haveI : IsProbabilityMeasure (initialEnsemble h e d) := cloudProb _ (hardNormalized (by positivity) d)
  haveI : IsProbabilityMeasure ((initialEnsemble h e d).map F) :=
    ⟨by rw [Measure.map_apply hf.measurable MeasurableSet.univ,preimage_univ,measure_univ]⟩
  let b : SamplerProfile := ⟨gasSection f t,hw.mild.sectionMeas t,
    fun _ => hw.mild.nonneg t ht _ _,hw.sectionInt ht,hn⟩
  obtain ⟨hi,hv,hg'⟩ := hw.marginalRate ht hn hd hq hs hl hk hb hpos hu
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
    (fun _ => hw.mild.strictPos hw.time hw.small ht _ _) (hw.movingKL hp ht hd hq hf hg hinv h1 hb hn)
    (hg'.trans_lt ENNReal.ofReal_lt_top).ne
end P23081
