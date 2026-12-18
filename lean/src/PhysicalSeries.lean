import StartWeight
import ReversibleKL
import CloudSelection
open MeasureTheory Set Filter
namespace P23081
variable {h : R3 → ℝ} {T e A B d t : ℝ} {f : GasField}
noncomputable def physicalSeries (f : GasField) (d t : ℝ) {s : ℕ} (x : GasTuple s) :=
  (factorialSeries d (startWeight f d ∘ rewind d t) x).toReal

theorem CloudWindow.physicalLaw (hw : CloudWindow h T e A B f) (hp : GasProfile h)
    (hd : 0 < d) (ht : 0 ≤ t) :
    (initialEnsemble h e d).map (fun z => evolve d z t) =
      (sectorVolume d).withDensity (startWeight f d ∘ rewind d t) := by
  have he := transportLikelihood (evolveAt d t) (rewindMeas d t) (evolveLeftInverse hd ht)
    (hw.startMeas d) (hw.startLaw hp d)
  rwa [(evolvePreserving hd ht).map_eq] at he

theorem CloudWindow.physicalDensity (hw : CloudWindow h T e A B f) (hp : GasProfile h)
    (hd : 0 < d) (ht : 0 ≤ t) (s : ℕ) :
    Measurable (physicalSeries f d t (s := s)) ∧
    OrderedDensity ((initialEnsemble h e d).map (fun z => evolve d z t)) d
      (physicalSeries f d t (s := s)) := by
  haveI := hw.prepared hp
  have hm := (hw.startMeas d).comp (rewindMeas d t)
  refine ⟨(seriesMeas hm d s).ennreal_toReal,?_⟩
  rw [hw.physicalLaw hp hd ht]
  apply orderedSeriesDensity hd hm
  · intro N z p
    exact startSnapshot hd f (rewindSnapshotEq hd t _ _ (forgetPermute p (packSector N z).2))
  rw [← hw.physicalLaw hp hd ht]
  exact (sampleWeightTransport hd (preparation (perturb h e)) (evolveAt d t)
    (Eventually.of_forall fun z => rfl) s).1
end P23081
