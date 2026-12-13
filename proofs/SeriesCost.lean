import SeriesIntensity
open MeasureTheory Real Set Filter
namespace P23081
variable {h : R3 → ℝ} {T e A B t d θ L : ℝ} {f : GasField}

noncomputable def firstSeries (f : GasField) (d t : ℝ) (y : GasState) :=
  physicalSeries f d t (fun _ : Fin 1 => y)

theorem CloudWindow.seriesFirst (hw : CloudWindow h T e A B f) (hp : GasProfile h)
    (hd : 0 < d) (ht : 0 ≤ t) :
    FirstIntensity d ((initialEnsemble h e d).map (fun z => evolve d z t)) (firstSeries f d t) := by
  obtain ⟨hm,ho⟩ := hw.physicalDensity hp hd ht 1
  exact ho.first hm hd

theorem CloudWindow.seriesInformation (hw : CloudWindow h T e A B f) (hp : GasProfile h)
    (ht : t ∈ Icc 0 T) (hd : d ∈ Ioc 0 1) (hq : θ ∈ Ioc 0 1)
    (hb : DensityClose (gasSection f t) (firstSeries f d t) (d^θ)) :
    let P := initialEnsemble h e d
    let J₀ := informationCost d P (gasSection f 0)
    let Jt := informationCost d (P.map (fun z => evolve d z t)) (gasSection f t)
    0 < J₀ ∧ |J₀-d/(12*√π)| ≤ exclusionError*d^2 ∧
      |Jt-J₀-gasBudget f t| ≤ 2*logTestConst*bridgeScale d θ :=
  hw.evolvedInformation hp ht hd hq (hw.seriesFirst hp hd.1 ht.1) hb
theorem CloudWindow.seriesCost (hw : CloudWindow h T e A B f) (hp : GasProfile h)
    (ht : t ∈ Icc 0 T) (hd : d ∈ Ioc 0 1) (hq : θ ∈ Ioc 0 1)
    (hb : DensityClose (gasSection f t) (firstSeries f d t) (d^θ))
    (hs : 1 ≤ |log d|) (hl : 1 ≤ L) (hk : d^θ ≤ 1/2) (hu : ∀ᵐ z, firstSeries f d t z ≤ L) :
    let P := initialEnsemble h e d
    let π₀ := countLaw (d^2)⁻¹ d
    let n := meanN (d^2)⁻¹ d
    let C := fun M => samplingCost M π₀ n
    let Pt := P.map (fun z => evolve d z t)
    C Pt ≠ ⊤ ∧ C P ≠ ⊤ ∧
    |(C Pt).toReal - (C P).toReal - gasBudget f t| ≤
      manyRate L (T*budgetRate A*e^2)*bridgeScale d θ :=
  hw.evolvedCost hp ht hd hq (hw.seriesFirst hp hd.1 ht.1) hb hs hl hk hu
end P23081
