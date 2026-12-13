import ReviewDefect
open MeasureTheory Real Set Filter Topology InformationTheory
open scoped ContDiff
namespace P23081
variable {h : R3 → ℝ} {T e A B d t r c C : ℝ} {f : GasField}

noncomputable def optimalCost (h : R3 → ℝ) (e d t : ℝ) :=
  let P := (initialEnsemble h e d).map (fun z => evolve d z t)
  let π₀ := countLaw (d^2)⁻¹ d
  (⨅ g, unorderedRisk P π₀ g) / ENNReal.ofReal (meanN (d^2)⁻¹ d)

theorem CloudWindow.initialPool (hw : CloudWindow h T e A B f) (hp : GasProfile h)
    (hd : d ∈ Ioc 0 1) :
    normalizedOne (firstSeries f d 0) =ᵐ[volume] normalizedOne (firstProfile f d) := by
  obtain ⟨u,hu,hk,_⟩ := hw.physicalOptimizer hp (left_mem_Icc.mpr hw.time.pos.le) hd
  rw [show (fun z => evolve d z 0) = id from funext (evolveZero d),Measure.map_id] at hk
  rw [← hu]
  exact ((hw.initialBest hp hd).2.1 u).mp hk

theorem PaperCloud.paperBest (p : PaperCloud h T r A B c C) (hp : GasProfile h) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ e ∈ Ioc 0 r, ∀ f, CloudWindow h T e A B f →
      |(optimalCost h e d 0).toReal-d/(12*√π)| ≤ baselineError*d^2 ∧
      klDiv (profileLaw (normalizedOne (firstSeries f d 0))) (profileLaw (gasSection f 0)) ≤
        ENNReal.ofReal (2*(excludedCoeff*d)^2) ∧
      ∀ t ∈ Icc 0 T, optimalCost h e d t ≠ ⊤ ∧
        |(optimalCost h e d t).toReal - (optimalCost h e d 0).toReal -
          (∫ s in Ioc 0 t, ∫ x, sphereD hardSection (f s x))| ≤
          manyRate treeRadius (T*|budgetRate A|)*bridgeScale d diameterPower := by
  filter_upwards [p.uniform] with d hd
  intro e he f hw
  obtain ⟨_,_,hi,hs⟩ := hd.2.2.2 _ he f hw
  have hz := (hw.paperOptimizer hp (left_mem_Icc.mpr p.time.pos.le) hd.1).1
  change samplingCost _ _ _ = optimalCost h e d 0 at hz
  rw [show (fun z => evolve d z 0) = id from funext (evolveZero d),Measure.map_id] at hz
  have heq : profileLaw (normalizedOne (firstSeries f d 0)) =
      profileLaw (normalizedOne (firstProfile f d)) :=
    withDensity_congr_ae ((hw.initialPool hp hd.1).mono fun _ hx => congrArg ENNReal.ofReal hx)
  rw [← hz,heq]
  refine ⟨hi.2.1,hi.2.2.2.2,?_⟩
  intro t ht
  have ht' : samplingCost _ _ _ = optimalCost h e d t := (hw.paperOptimizer hp ht hd.1).1
  rw [← ht',← hw.paperBudget]
  exact ⟨(hs t ht).1,(hs t ht).2.2.1⟩
end P23081
