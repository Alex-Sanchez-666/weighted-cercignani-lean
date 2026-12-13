import ReviewRange
open MeasureTheory Real Set Filter Topology InformationTheory
open scoped ContDiff
namespace P23081
variable {h : R3 → ℝ} {T e A B d t r c C : ℝ} {f : GasField}

noncomputable def snapshotCost (h : R3 → ℝ) (f : GasField) (e d t : ℝ) :=
  let R := (initialEnsemble h e d).map (fun z => forgetLabels (evolve d z t))
  let Q := (poissonCloud (d^2)⁻¹ (profileLaw (gasSection f t))).map forgetLabels
  d^2 * (klDiv R Q).toReal

theorem CloudWindow.snapshotCostEq (hw : CloudWindow h T e A B f) (hp : GasProfile h)
    (ht : t ∈ Icc 0 T) (hd : d ∈ Ioc 0 1) (hs : 2 ≤ |log d|) (hc : PhysicalPower f T d) :
    informationCost d ((initialEnsemble h e d).map (fun z => evolve d z t)) (gasSection f t) =
      snapshotCost h f e d t := by
  have he := (hw.unorderedInformation hp ht hd hs hc).2
  rw [Measure.map_map forgetMeas (evolveAt d t)] at he
  exact he

theorem PaperCloud.paperDefect (p : PaperCloud h T r A B c C) (hp : GasProfile h) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ e ∈ Ioc 0 r, ∀ f, CloudWindow h T e A B f →
      0 < snapshotCost h f e d 0 ∧
      |snapshotCost h f e d 0 - d/(12*√π)| ≤ exclusionError*d^2 ∧
      ∀ t ∈ Icc 0 T, |snapshotCost h f e d t - snapshotCost h f e d 0 -
        (∫ s in Ioc 0 t, ∫ x, sphereD hardSection (f s x))| ≤
        2*logTestConst*bridgeScale d diameterPower := by
  filter_upwards [p.uniform] with d hδ
  intro e he f hw
  obtain ⟨hc,hi,_⟩ := hδ.2.2.2 _ he f hw
  have h0 := hw.snapshotCostEq hp (left_mem_Icc.mpr p.time.pos.le) hδ.1 hδ.2.1 hc
  rw [show (fun z => evolve d z 0) = id from funext (evolveZero d),Measure.map_id] at h0
  rw [← h0]
  refine ⟨hi.1,hi.2.1,?_⟩
  intro t ht
  rw [← hw.snapshotCostEq hp ht hδ.1 hδ.2.1 hc,← hw.paperBudget]
  exact hi.2.2 t ht
end P23081
