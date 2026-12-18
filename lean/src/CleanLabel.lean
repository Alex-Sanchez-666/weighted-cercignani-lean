import PassageBalance
open MeasureTheory Real Set
namespace P23081
variable {s k : ℕ} {ι κ : Type} {b : Bool} {d t : ℝ} {hd : 0 < d} {X : ℝ → GasTuple s}

variable {p : GasTuple (k+1)} {P Q : ContactPatch s k b}

theorem ContactPatch.onTrack.distance (hp : P.onTrack hd X) (ha : p ∈ P.region d) :
    let z := joinedLine X (P.clock hd p) p
    ‖(z (obsIndex (k+1) P.i)).1 - (z (hidIndex s P.j)).1‖ = d := by
  obtain ⟨w,n,y,hh,he,hs⟩ := hp.read ha
  have hn := (P.valid.regular _ _ _ _ hh).2
  simp [hs,mixedState,obsIndex,hidIndex,tupleJoinLeft,tupleJoinRight,insertPartner,
    norm_smul,abs_of_pos hd,hn]

theorem contactLabels (hq : Q.onTrack hd X) (ha : p ∈ Q.region d)
    (he : P.clock hd p = Q.clock hd p)
    (hs : singleContact d (joinedLine X (P.clock hd p) p) (obsIndex (k+1) P.i) (hidIndex s P.j)) :
    Q.i = P.i ∧ Q.j = P.j := by
  have hh := hq.distance ha
  rw [he] at hs
  by_contra h
  have hl := hs (obsIndex (k+1) Q.i) (hidIndex s Q.j)
    (by simp [obsIndex,hidIndex]) (by simpa [obsIndex,hidIndex] using h)
    (by simp [obsIndex,hidIndex])
  exact hl.ne hh.symm

def ContactPatch.clean (P : ContactPatch s k b) (hd : 0 < d) (X : ℝ → GasTuple s) :=
  {p | singleContact d (joinedLine X (P.clock hd p) p) (obsIndex (k+1) P.i) (hidIndex s P.j)}

theorem ContactPatch.cleanMeas (P : ContactPatch s k b) (hd : 0 < d) (hx : Measurable X) :
    MeasurableSet (P.clean hd X) :=
  measurableSet_setOf.mpr (singleMeas d (joinedMeas hx (P.clockMeas hd) measurable_id) _ _)

theorem ContactPatch.trimClock (P : ContactPatch s k b) (hd : 0 < d)
    {E : Set (GasTuple (k+1))} (hm : MeasurableSet E) (ha : p ∈ (P.trim d hm).region d) :
    (P.trim d hm).clock hd p = P.clock hd p := by
  rw [ContactPatch.regionImage] at ha
  obtain ⟨z,hz,rfl⟩ := ha
  exact (((P.trim d hm).hasClock hd).choose_spec.2 z hz).trans
    ((P.hasClock hd).choose_spec.2 z hz.1).symm
end P23081
