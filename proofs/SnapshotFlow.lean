import SnapshotPermutation
open MeasureTheory Set Filter
namespace P23081
noncomputable section
open Classical
def liftSnapshot (F : Cloud → Cloud) (y : Snapshot) : Snapshot :=
  if h : ∃ z, forgetLabels z = y then forgetLabels (F (Classical.choose h)) else y

theorem liftSnapshotApply {F : Cloud → Cloud}
    (hc : ∀ z u, forgetLabels z = forgetLabels u → forgetLabels (F z) = forgetLabels (F u))
    (z : Cloud) : liftSnapshot F (forgetLabels z) = forgetLabels (F z) := by
  rw [liftSnapshot,dif_pos (show ∃ u, forgetLabels u = forgetLabels z from ⟨z,rfl⟩)]
  exact hc _ _ (Classical.choose_spec (show ∃ u, forgetLabels u = forgetLabels z from ⟨z,rfl⟩))

theorem liftSnapshotMeas {F : Cloud → Cloud} (hf : Measurable F)
    (hc : ∀ z u, forgetLabels z = forgetLabels u → forgetLabels (F z) = forgetLabels (F u)) :
    Measurable (liftSnapshot F) := by
  intro S hs
  apply MeasurableSpace.map_def.mpr
  rw [← preimage_comp,show liftSnapshot F ∘ forgetLabels = forgetLabels ∘ F from
    funext (liftSnapshotApply hc)]
  exact (forgetMeas.comp hf) hs

def snapshotFlow (d t : ℝ) := liftSnapshot (fun z => evolve d z t)

theorem snapshotFlowMeas {d : ℝ} (hd : 0 < d) (t : ℝ) : Measurable (snapshotFlow d t) :=
  liftSnapshotMeas (evolveAt d t) (fun _ _ => evolveSnapshotEq hd t)

theorem snapshotFlowApply {d : ℝ} (hd : 0 < d) (t : ℝ) (z : Cloud) :
    snapshotFlow d t (forgetLabels z) = forgetLabels (evolve d z t) :=
  liftSnapshotApply (F := fun z => evolve d z t) (fun _ _ => evolveSnapshotEq hd t) z

theorem turnSnapshotEq (z u : Cloud) (he : forgetLabels z = forgetLabels u) :
    forgetLabels (turnCloud z) = forgetLabels (turnCloud u) := by
  have h := congrArg (fun y => y.particles.map (fun a => (a.1,-a.2))) he
  simp only [forgetLabels,Multiset.map_map] at h
  exact congrArg Snapshot.mk h

theorem rewindSnapshotEq {d : ℝ} (hd : 0 < d) (t : ℝ) (z u : Cloud)
    (he : forgetLabels z = forgetLabels u) :
    forgetLabels (rewind d t z) = forgetLabels (rewind d t u) :=
  turnSnapshotEq _ _ (evolveSnapshotEq hd t (turnSnapshotEq _ _ he))

def snapshotBack (d t : ℝ) := liftSnapshot (rewind d t)

theorem snapshotBackMeas {d : ℝ} (hd : 0 < d) (t : ℝ) : Measurable (snapshotBack d t) :=
  liftSnapshotMeas (rewindMeas d t) (rewindSnapshotEq hd t)

theorem snapshotBackApply {d : ℝ} (hd : 0 < d) (t : ℝ) (z : Cloud) :
    snapshotBack d t (forgetLabels z) = forgetLabels (rewind d t z) :=
  liftSnapshotApply (rewindSnapshotEq hd t) z
end
end P23081
