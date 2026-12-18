import DrawOptimizer
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {s : ℕ} {δ t T e A B θ : ℝ} {h : R3 → ℝ} {f : GasField}
open InformationTheory

theorem ordinary (hw : CloudWindow h T e A B f) (hp : GasProfile h)
    (ht : t ∈ Icc 0 T) (hT : T ≤ treeWindow)
    (hd : δ ∈ Ioc 0 1) (hd' : δ ≤ 1/4) (hs : 1 ≤ s) (hu : (s:ℝ) ≤ |log δ|)
    (hc : PhysicalPower f T δ) (hk : δ^diameterPower ≤ 1/2)
    (hsmall : drawMult*δ^(drawEx diameterPower) ≤ 1/2) :
    let U := ordinaryLaw ((initialEnsemble h e δ).map (fun z => evolve δ z t)) s
    let V := sample (profileLaw (normalizedOne (firstSeries f δ t))) s
    let B₀ := sample (profileLaw (gasSection f t)) s
    IsProbabilityMeasure U ∧ IsProbabilityMeasure V ∧
    eventTV U V ≤ ordinaryRate 1*(δ^(diameterPower/2)+s*δ^diameterPower) ∧
    sampleInf U ≤ klDiv U B₀ ∧
    klDiv U B₀ ≤ ENNReal.ofReal (drawKLRate*bridgeScale δ (drawEx diameterPower)) ∧
    LabelOptimizer U := by
  intro U V B₀
  have hb (z : GasState) : 0 < gasSection f t z := hw.mild.strictPos hw.time hw.small ht _ _
  let b : SamplerProfile := ⟨gasSection f t,hw.mild.sectionMeas t,fun z => (hb z).le,
    hw.sectionInt ht,hw.unitMass hp ht⟩
  obtain ⟨hi,hj,hv⟩ := hw.powerOrdinary hp ht hd hs hu hd' hc hk
  haveI : IsProbabilityMeasure U := hi
  have he : klDiv U B₀ ≤ ENNReal.ofReal (drawKLRate*bridgeScale δ (drawEx diameterPower)) :=
    (ordinary_information hw hp ht hT hd diameterPowerRange hs hu hsmall (hc t ht s hu)).2
  refine ⟨hi,hj,hv,?_,he,?_⟩
  · exact iInf_le (fun g : SamplerProfile => klDiv U (sample g.law s)) b
  exact ordinary_optimum (b := b) hs hb (ne_top_of_le_ne_top ENNReal.ofReal_ne_top he)

lemma ordinary_small :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, drawMult*δ^(drawEx diameterPower) ≤ 1/2 := by
  have ht : Tendsto (fun δ : ℝ => drawMult*δ^(drawEx diameterPower)) (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.zero_rpow (drawEx_range diameterPowerRange).1.ne'] using
      (((Real.continuous_rpow_const (show 0 ≤ drawEx diameterPower from
        (drawEx_range diameterPowerRange).1.le)).continuousAt (x := (0:ℝ))).tendsto.const_mul
        drawMult).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  exact ht.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2))

end P23081.V3

