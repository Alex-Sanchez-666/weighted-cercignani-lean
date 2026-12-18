import ReverseEvolution
open MeasureTheory Real Set Filter
namespace P23081
variable {d t : ℝ}

theorem turnPreserving (d : ℝ) : MeasurePreserving turnCloud (sectorVolume d) (sectorVolume d) := by
  have hn : MeasurePreserving (fun x : R3 => -x) volume volume :=
    ⟨measurable_neg,Measure.map_neg_eq_self _⟩
  have hp := (MeasurePreserving.id (volume : Measure R3)).prod hn
  refine ⟨turnMeas,?_⟩
  rw [sectorVolume,poissonCloud,Measure.map_sum turnMeas.aemeasurable]
  congr 1
  funext N
  let g := fun (z : GasTuple N) i => ((z i).1,-(z i).2)
  have hg : MeasurePreserving g (sample volume N) (sample volume N) :=
    measurePreserving_pi (fun _ : Fin N => volume) (fun _ => volume)
      (f := fun _ => Prod.map id (fun x : R3 => -x)) (fun _ => hp)
  have he : turnCloud ∘ packSector N = packSector N ∘ g := rfl
  rw [Measure.map_smul,Measure.map_map turnMeas (packSectorMeas N),he,
    ← Measure.map_map (packSectorMeas N) hg.measurable,hg.map_eq]

theorem evolveRightInverse (hd : 0 < d) (ht : 0 ≤ t) :
    ∀ᵐ z ∂sectorVolume d, evolve d (rewind d t z) t = z := by
  filter_upwards [(turnPreserving d).quasiMeasurePreserving.ae (evolveLeftInverse hd ht)] with z hz
  have he := congrArg turnCloud hz
  simp only [rewind,turnTwice] at he
  exact he

theorem rewindAC (hd : 0 < d) (ht : 0 ≤ t) :
    (sectorVolume d).map (rewind d t) ≪ sectorVolume d := by
  have h : Measure.QuasiMeasurePreserving (fun z => evolve d z t) (sectorVolume d) (sectorVolume d) :=
    ⟨evolveAt d t,evolveAC hd ht⟩
  have g := (turnPreserving d).quasiMeasurePreserving
  exact (g.comp (h.comp g)).absolutelyContinuous
end P23081
