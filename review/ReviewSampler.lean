import ReviewVariation
open MeasureTheory Real Set Filter Topology InformationTheory
open scoped ContDiff
namespace P23081
variable {h : R3 → ℝ} {T e A B d t : ℝ} {f : GasField}

noncomputable def unorderedRisk (R : Measure Cloud) (π₀ : Measure ℕ) (g : SamplerProfile) :=
  klDiv (R.map forgetLabels) ((g.cloud π₀).map forgetLabels)

theorem CloudWindow.paperOptimizer (hw : CloudWindow h T e A B f) (hp : GasProfile h)
    (ht : t ∈ Icc 0 T) (hd : d ∈ Ioc 0 1) :
    let P := (initialEnsemble h e d).map (fun z => evolve d z t)
    let π₀ := countLaw (d^2)⁻¹ d
    let F := unorderedRisk P π₀
    let n := meanN (d^2)⁻¹ d
    samplingCost P π₀ n = (⨅ g, F g) / ENNReal.ofReal n ∧
    ∃ u : SamplerProfile, u.val = normalizedOne (firstSeries f d t) ∧
      F u = (⨅ g, F g) ∧ F u ≠ ⊤ ∧
      ∀ g : SamplerProfile, F g = (⨅ g, F g) ↔ g.val =ᵐ[volume] u.val := by
  intro P π₀ F n
  have he (g : SamplerProfile) : F g = klDiv P (g.cloud π₀) := hw.unorderedSampler hp ht.1 hd g
  have hi : (⨅ g, F g) = samplerInf P π₀ := iInf_congr he
  obtain ⟨u,hu,hb,hf,hg⟩ := hw.physicalOptimizer hp ht hd
  rw [hi]
  refine ⟨rfl,u,hu,(he u).trans hb,(he u).trans_ne hf,?_⟩
  intro g
  rw [he,← show klDiv P (u.cloud π₀) = samplerInf P π₀ from hb]
  exact (hg g).trans (samplerLawEq g u)

theorem CloudWindow.paperBudget (hw : CloudWindow h T e A B f) :
    gasBudget f t = ∫ s in Ioc 0 t, ∫ x, sphereD hardSection (f s x) := by
  apply integral_congr_ae
  filter_upwards with s
  apply integral_congr_ae
  filter_upwards with x
  have hm : Measurable (f s x) := (hw.mild.sectionMeas s).comp
    (f := fun v => (x,v)) (measurable_const.prodMk measurable_id)
  exact (sphereDEq hardSection hm).symm
end P23081
