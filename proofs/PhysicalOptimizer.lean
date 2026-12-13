import PhysicalBest
open MeasureTheory InformationTheory Real Set Filter
namespace P23081
variable {h : R3 → ℝ} {T e A B t d : ℝ} {f : GasField}

theorem CloudWindow.physicalOptimizer (hw : CloudWindow h T e A B f) (hp : GasProfile h)
    (ht : t ∈ Icc 0 T) (hd : d ∈ Ioc 0 1) :
    let P := (initialEnsemble h e d).map (fun z => evolve d z t)
    let π₀ := countLaw (d^2)⁻¹ d
    ∃ u : SamplerProfile, u.val = normalizedOne (firstSeries f d t) ∧
      klDiv P (u.cloud π₀) = samplerInf P π₀ ∧ klDiv P (u.cloud π₀) ≠ ⊤ ∧
      ∀ g : SamplerProfile, klDiv P (g.cloud π₀) = klDiv P (u.cloud π₀) ↔ g.law = u.law := by
  obtain ⟨hm,hi⟩ := hw.firstSeriesInt hp hd.1 ht.1
  have hv := (hw.seriesMoment hp ht hd).1
  let u : SamplerProfile := ⟨normalizedOne (firstSeries f d t),hm.div_const _,
    fun _ => div_nonneg ENNReal.toReal_nonneg hv.le,hi.div_const _,
    by unfold normalizedOne; rw [integral_div,div_self hv.ne']⟩
  obtain ⟨hf,he,_⟩ := hw.physicalBest hp ht hd
  have hu := (he u).mpr (EventuallyEq.refl _ _)
  refine ⟨u,rfl,hu,hu.trans_ne hf,fun g => ?_⟩
  rw [hu,samplerLawEq]
  exact he g
end P23081
