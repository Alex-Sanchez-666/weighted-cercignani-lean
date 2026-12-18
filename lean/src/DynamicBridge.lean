import InitialReadout
open MeasureTheory Real Set Filter
namespace P23081
theorem dynamicBridge {h : R3 → ℝ} {T e A B t δ θ : ℝ} {f : GasField}
    {F G : Cloud → Cloud} {q : GasState → ℝ}
    (hw : CloudWindow h T e A B f) (hp : GasProfile h) (ht : t ∈ Icc 0 T)
    (hd : δ ∈ Ioc 0 1) (hq : θ ∈ Ioc 0 1)
    (hf : MeasurePreserving F (sectorVolume δ) (sectorVolume δ))
    (hg : Measurable G) (hinv : ∀ᵐ x ∂sectorVolume δ, G (F x) = x)
    (h1 : FirstIntensity δ ((initialEnsemble h e δ).map F) q)
    (hb : ReadoutApproximation f t (δ^θ) q)
    (hn : (∫ z, gasSection f t z) = 1)
    (hEntropy : crossLog (gasSection f 0) (gasSection f 0) -
      crossLog (gasSection f t) (gasSection f t) = gasBudget f t) :
    let J₀ := informationCost δ (initialEnsemble h e δ) (gasSection f 0)
    let Jt := informationCost δ ((initialEnsemble h e δ).map F) (gasSection f t)
    0 < J₀ ∧ |J₀-δ/(12*√π)| ≤ exclusionError*δ^2 ∧
      |Jt-J₀-gasBudget f t| ≤ 2*logTestConst*bridgeScale δ θ := by
  exact preparedBridge hw hp ht hd hq hf hg hinv (hw.initialIntensity hp hd.1 (initialSmall hd))
    h1 (hw.initialReadout hp hd hq) hb hn hEntropy
end P23081
