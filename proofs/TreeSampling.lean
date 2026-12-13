import ContactFlux
open MeasureTheory InformationTheory Real Set Filter
namespace P23081
variable {h : R3 → ℝ} {T e A B d t θ U : ℝ} {f : GasField} {D : TreeDomain} {s : ℕ}

theorem CloudWindow.treeFew (hw : CloudWindow h T e A B f) (hp : GasProfile h)
    (ht : t ∈ Icc 0 T) (hd : d ∈ Ioc 0 1) (hq : θ ∈ Ioc 0 1)
    (hs : 1 ≤ s) (hs' : (s:ℝ) ≤ |log d|) (hT : U ≤ treeWindow) (hu : t ∈ Icc 0 U)
    (he : ContactExpansion D (contactSeries f d) d U) (ha : ∀ᵐ x, x ∈ D s t)
    (hc : (∫ x : GasTuple s, |physicalSeries f d t x - restrictedProduct f t d x|) ≤ d^θ)
    (hk : exclusionFactor*d^θ ≤ 1/2) :
    klDiv (pooledTuple (physicalSeries f d t (s := s))) (sample (profileLaw (gasSection f t)) s) ≤
      ENNReal.ofReal (fewRate treeRadius exclusionFactor*bridgeScale d θ) := by
  obtain ⟨hm,ho⟩ := hw.physicalDensity hp hd.1 ht.1 s
  exact hw.pathTupleKL hp ht hd hq hs hs' treeRadiusOne (evolveAt d t)
    ((hw.evolved hp hd.1).mono fun _ hz => hz t ht.1) ho hm
    (hw.treeCeiling hd.1 hT (hw.fluxTree hp he) hu s ha)
    (hw.tupleError hp ht hd hq hs' ho.int hc) hk

theorem CloudWindow.treeMany (hw : CloudWindow h T e A B f) (hp : GasProfile h)
    (ht : t ∈ Icc 0 T) (hd : d ∈ Ioc 0 1) (hq : θ ∈ Ioc 0 1)
    (hs : 1 ≤ |log d|) (hT : U ≤ treeWindow) (hu : t ∈ Icc 0 U)
    (he : ContactExpansion D (contactSeries f d) d U) (ha : ∀ᵐ x, x ∈ D 1 t)
    (hc : (∫ x : GasTuple 1, |physicalSeries f d t x - tupleDensity f t x|) ≤ d^θ)
    (hk : d^θ ≤ 1/2) :
    let P := initialEnsemble h e d
    let π₀ := countLaw (d^2)⁻¹ d
    let n := meanN (d^2)⁻¹ d
    let C := fun Q => samplingCost Q π₀ n
    let Pt := P.map (fun z => evolve d z t)
    C Pt ≠ ⊤ ∧ C P ≠ ⊤ ∧
    |(C Pt).toReal - (C P).toReal - gasBudget f t| ≤
      manyRate treeRadius (T*budgetRate A*e^2)*bridgeScale d θ :=
  hw.seriesCost hp ht hd hq (hw.closeFromOne hp hd.1 ht hc) hs treeRadiusOne hk
    (hw.treeFirstCeiling hd.1 hT (hw.fluxTree hp he) hu ha)
end P23081
