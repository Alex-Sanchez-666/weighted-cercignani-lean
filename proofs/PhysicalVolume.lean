import LiouvilleFlow
open MeasureTheory Real Set Filter
namespace P23081
variable {h : R3 → ℝ} {T e A B t d θ L : ℝ} {f : GasField} {q : GasState → ℝ}

theorem physicalVolume (hd : 0 < d) (ht : 0 ≤ t) :
    MeasurePreserving (fun z => evolve d z t)
      ((sectorVolume d).restrict (noOverlap d)) ((sectorVolume d).restrict (noOverlap d)) := by
  have he : (fun z => evolve d z t) ⁻¹' noOverlap d =ᵐ[sectorVolume d] noOverlap d := by
    filter_upwards [interiorEndpoint hd t,regularSectorAE hd] with z hz hr
    apply propext
    change evolve d z t ∈ noOverlap d ↔ z ∈ noOverlap d
    by_cases ho : z ∈ noOverlap d
    · exact iff_of_true (hz _ _ (evolveRegular hd ho hr ht)) ho
    rw [evolveOutside ho]
  have hh := (evolvePreserving hd ht).restrict_preimage (noOverlapMeas d)
  rwa [Measure.restrict_congr_set he] at hh

theorem CloudWindow.evolvedInformation (hw : CloudWindow h T e A B f) (hp : GasProfile h)
    (ht : t ∈ Icc 0 T) (hd : d ∈ Ioc 0 1) (hq : θ ∈ Ioc 0 1)
    (h1 : FirstIntensity d ((initialEnsemble h e d).map (fun z => evolve d z t)) q)
    (hb : DensityClose (gasSection f t) q (d^θ)) :
    let P := initialEnsemble h e d
    let J₀ := informationCost d P (gasSection f 0)
    let Jt := informationCost d (P.map (fun z => evolve d z t)) (gasSection f t)
    0 < J₀ ∧ |J₀-d/(12*√π)| ≤ exclusionError*d^2 ∧
      |Jt-J₀-gasBudget f t| ≤ 2*logTestConst*bridgeScale d θ :=
  particleBridge hw hp ht hd hq (evolvePreserving hd.1 ht.1) (rewindMeas d t)
    (evolveLeftInverse hd.1 ht.1) h1 (hw.pathReadout hp ht hd hq (evolveAt d t)
      ((hw.evolved hp hd.1).mono (fun _ hz => hz t ht.1)) h1 hb)

theorem CloudWindow.evolvedCost (hw : CloudWindow h T e A B f) (hp : GasProfile h)
    (ht : t ∈ Icc 0 T) (hd : d ∈ Ioc 0 1) (hq : θ ∈ Ioc 0 1)
    (h1 : FirstIntensity d ((initialEnsemble h e d).map (fun z => evolve d z t)) q)
    (hb : DensityClose (gasSection f t) q (d^θ))
    (hs : 1 ≤ |log d|) (hl : 1 ≤ L) (hk : d^θ ≤ 1/2) (hu : ∀ᵐ z, q z ≤ L) :
    let P := initialEnsemble h e d
    let π₀ := countLaw (d^2)⁻¹ d
    let n := meanN (d^2)⁻¹ d
    let C := fun M => samplingCost M π₀ n
    let Pt := P.map (fun z => evolve d z t)
    C Pt ≠ ⊤ ∧ C P ≠ ⊤ ∧
    |(C Pt).toReal - (C P).toReal - gasBudget f t| ≤
      manyRate L (T*budgetRate A*e^2)*bridgeScale d θ :=
  hw.pathCost hp ht hd hq (evolvePreserving hd.1 ht.1) (rewindMeas d t)
    (evolveLeftInverse hd.1 ht.1) ((hw.evolved hp hd.1).mono (fun _ hz => hz t ht.1))
    h1 hb hs hl hk hu
end P23081
