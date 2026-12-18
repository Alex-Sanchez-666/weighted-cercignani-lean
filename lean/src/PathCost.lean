import TuplePath
open MeasureTheory Real Set Filter
namespace P23081
variable {h : R3 → ℝ} {T e A B t d θ L : ℝ} {f : GasField}
    {F G : Cloud → Cloud} {q : GasState → ℝ}

theorem CloudWindow.pathCost (hw : CloudWindow h T e A B f) (hp : GasProfile h)
    (ht : t ∈ Icc 0 T) (hd : d ∈ Ioc 0 1) (hq : θ ∈ Ioc 0 1)
    (hf : MeasurePreserving F (sectorVolume d) (sectorVolume d))
    (hg : Measurable G) (hinv : ∀ᵐ x ∂sectorVolume d, G (F x) = x)
    (hc : ∀ᵐ z ∂initialEnsemble h e d, ParticlePath d 0 z t (F z))
    (h1 : FirstIntensity d ((initialEnsemble h e d).map F) q)
    (hb : DensityClose (gasSection f t) q (d^θ))
    (hs : 1 ≤ |log d|) (hl : 1 ≤ L) (hk : d^θ ≤ 1/2)
    (hu : ∀ᵐ z, q z ≤ L) :
    let P := initialEnsemble h e d
    let π₀ := countLaw (d^2)⁻¹ d
    let n := meanN (d^2)⁻¹ d
    let C := fun M => samplingCost M π₀ n
    C (P.map F) ≠ ⊤ ∧ C P ≠ ⊤ ∧
    |(C (P.map F)).toReal - (C P).toReal - gasBudget f t| ≤
      manyRate L (T*budgetRate A*e^2)*bridgeScale d θ :=
  hw.particleCost hp ht hd hq hf hg hinv (hc.mono fun _ hz => hz.countEq) h1
    (hw.pathReadout hp ht hd hq hf.measurable hc h1 hb) hs hl hk hb.nonneg hu
end P23081
