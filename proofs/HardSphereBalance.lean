import PairSymmetry
open MeasureTheory Real Set Filter
namespace P23081
theorem CloudWindow.unitMass {h : R3 → ℝ} {T e A B t : ℝ} {f : GasField}
    (hw : CloudWindow h T e A B f) (hp : GasProfile h) (ht : t ∈ Icc 0 T) :
    (∫ z, gasSection f t z) = 1 :=
  hw.massConservation hp hardSphereSymmetry ht

theorem CloudWindow.hTheorem {h : R3 → ℝ} {T e A B t : ℝ} {f : GasField}
    (hw : CloudWindow h T e A B f) (ht : t ∈ Icc 0 T) :
    crossLog (gasSection f 0) (gasSection f 0) -
      crossLog (gasSection f t) (gasSection f t) = gasBudget f t :=
  hw.entropyBalance hardSphereSymmetry ht

theorem particleBridge {h : R3 → ℝ} {T e A B t δ θ : ℝ} {f : GasField}
    {F G : Cloud → Cloud} {q : GasState → ℝ}
    (hw : CloudWindow h T e A B f) (hp : GasProfile h) (ht : t ∈ Icc 0 T)
    (hd : δ ∈ Ioc 0 1) (hq : θ ∈ Ioc 0 1)
    (hf : MeasurePreserving F (sectorVolume δ) (sectorVolume δ))
    (hg : Measurable G) (hinv : ∀ᵐ x ∂sectorVolume δ, G (F x) = x)
    (h1 : FirstIntensity δ ((initialEnsemble h e δ).map F) q)
    (hb : ReadoutApproximation f t (δ^θ) q) :
    let J₀ := informationCost δ (initialEnsemble h e δ) (gasSection f 0)
    let Jt := informationCost δ ((initialEnsemble h e δ).map F) (gasSection f t)
    0 < J₀ ∧ |J₀-δ/(12*√π)| ≤ exclusionError*δ^2 ∧
      |Jt-J₀-gasBudget f t| ≤ 2*logTestConst*bridgeScale δ θ :=
  dynamicBridge hw hp ht hd hq hf hg hinv h1 hb (hw.unitMass hp ht) (hw.hTheorem ht)

variable {h : R3 → ℝ} {T e A B t d θ L : ℝ} {f : GasField}
    {F G : Cloud → Cloud} {q : GasState → ℝ}

theorem CloudWindow.particleCost (hw : CloudWindow h T e A B f) (hp : GasProfile h)
    (ht : t ∈ Icc 0 T) (hd : d ∈ Ioc 0 1) (hq : θ ∈ Ioc 0 1)
    (hf : MeasurePreserving F (sectorVolume d) (sectorVolume d))
    (hg : Measurable G) (hinv : ∀ᵐ x ∂sectorVolume d, G (F x) = x)
    (hc : ∀ᵐ z ∂initialEnsemble h e d, (F z).1 = z.1)
    (h1 : FirstIntensity d ((initialEnsemble h e d).map F) q)
    (hb : ReadoutApproximation f t (d^θ) q)
    (hs : 1 ≤ |log d|) (hl : 1 ≤ L) (hk : d^θ ≤ 1/2)
    (hpos : ∀ z, 0 ≤ q z) (hu : ∀ᵐ z, q z ≤ L) :
    let P := initialEnsemble h e d
    let π₀ := countLaw (d^2)⁻¹ d
    let n := meanN (d^2)⁻¹ d
    let C := fun M => samplingCost M π₀ n
    C (P.map F) ≠ ⊤ ∧ C P ≠ ⊤ ∧
    |(C (P.map F)).toReal - (C P).toReal - gasBudget f t| ≤
      manyRate L (T*budgetRate A*e^2)*bridgeScale d θ :=
  hw.many hp ht hd hq hf hg hinv hc h1 hb (hw.unitMass hp ht) hs hl hk hpos hu (hw.hTheorem ht)

end P23081
