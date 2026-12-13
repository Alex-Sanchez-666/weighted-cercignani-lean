import InitialDensity
open MeasureTheory Real Set Filter
namespace P23081
theorem preparedBridge {h : R3 → ℝ} {T e A B t δ θ : ℝ} {f : GasField}
    {F G : Cloud → Cloud} {p q : GasState → ℝ}
    (hw : CloudWindow h T e A B f) (hp : GasProfile h) (ht : t ∈ Icc 0 T)
    (hd : δ ∈ Ioc 0 1) (hq : θ ∈ Ioc 0 1)
    (hf : MeasurePreserving F (sectorVolume δ) (sectorVolume δ))
    (hg : Measurable G) (hinv : ∀ᵐ x ∂sectorVolume δ, G (F x) = x)
    (h0 : FirstIntensity δ (initialEnsemble h e δ) p)
    (h1 : FirstIntensity δ ((initialEnsemble h e δ).map F) q)
    (ha : ReadoutApproximation f 0 (δ^θ) p) (hb : ReadoutApproximation f t (δ^θ) q)
    (hn : (∫ z, gasSection f t z) = 1)
    (hEntropy : crossLog (gasSection f 0) (gasSection f 0) -
      crossLog (gasSection f t) (gasSection f t) = gasBudget f t) :
    let J₀ := informationCost δ (initialEnsemble h e δ) (gasSection f 0)
    let Jt := informationCost δ ((initialEnsemble h e δ).map F) (gasSection f t)
    0 < J₀ ∧ |J₀-δ/(12*√π)| ≤ exclusionError*δ^2 ∧
      |Jt-J₀-gasBudget f t| ≤ 2*logTestConst*bridgeScale δ θ := by
  haveI := hw.prepared hp
  haveI : IsProbabilityMeasure (initialEnsemble h e δ) :=
    cloudProb _ (hardNormalized (by positivity) δ)
  obtain ⟨w,hm,he,hi⟩ := hw.initialDensity hp hd.1 h0 ha
  have hu := hw.initialCost hp hd
  exact ⟨hu.1,hu.2,informationBridge hw ht hd hq hm he hf hg hinv hi h0 h1 ha hb
    (hw.initialMass hp) hn hEntropy⟩
end P23081
