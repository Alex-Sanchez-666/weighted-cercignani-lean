import BackwardCover
open MeasureTheory Real Set
namespace P23081
variable {s k : ℕ} {ι κ : Type} {b : Bool} {d t : ℝ} {hd : 0 < d} {X : ℝ → GasTuple s}

variable {x : GasTuple s} {L : Set (GasTuple s)} {r u : ℝ} {p q : GasTuple (k+1)}

variable {h : R3 → ℝ} {T e A B : ℝ} {f : GasField}

theorem PatchFamily.outgoingHit (P : PatchFamily ι k hd X t true) (i : ι)
    (hp : p ∈ P.zone (some i))
    (hs : p ∈ (P.patch i).clean hd X) :
    let z := joinedLine X (P.time (some i) p) p
    Outgoing d (phasePos z) (phaseVel z) ∧ phasePos (X (P.time (some i) p)) ∈ allowed d s := by
  let U := P.patch i
  obtain ⟨w,n,y,hh,he,hz⟩ := (P.track i).read hp
  obtain ⟨hr,hn⟩ := U.valid.regular _ _ _ _ hh
  have hv : 0 < inner ℝ ((X (U.clock hd p) U.i).2-w) n := by
    rw [P.track i p hp]
    exact U.valid.side _ _ _ _ hh hr hn
  change singleContact d _ _ _ at hs
  rw [hz] at hs
  have hb := mixedHit hn hv hs
  rw [← hz] at hb
  have ha := mixedObservedFree hb (by simp [hiddenColor,obsIndex,hidIndex])
  rw [joinedObsPos] at ha
  exact ⟨hb.outgoing hd,ha⟩

theorem endpointOutgoing (hn : endpointWeight f d X 0 p ≠ 0) :
    Outgoing d (phasePos (joinedLine X 0 p)) (phaseVel (joinedLine X 0 p)) := by
  rw [endpointZero] at hn
  have ha : packSector _ (joinedLine X 0 p) ∈ noOverlap d := by
    by_contra he
    apply hn
    simp [startWeight,he]
  exact fun i j hij => Or.inl (ha i j hij)

theorem SegmentedTrack.sourceState (hs : SegmentedTrack d t x X L) (hd : 0 < d)
    (ht : 0 < t) (hw : CloudWindow h T e A B f)
    {i : Option (FlightLabel L k)} (hp : p ∈ (hs.family hd k true).zone i)
    (hn : (hs.family hd k true).density hw hs.balance.1 i p ≠ 0) :
    let u := (hs.family hd k true).time i p
    let z := joinedLine X u p
    u ∈ Ico 0 t ∧ Outgoing d (phasePos z) (phaseVel z) ∧
      (u = 0 ∨ phasePos (X u) ∈ allowed d s) := by
  cases i with
  | none => exact ⟨⟨le_rfl,ht⟩,endpointOutgoing (f := f) hn,Or.inl rfl⟩
  | some i =>
    have hi := (hs.family hd k true).inside i p hp
    have ho := (hs.family hd k true).outgoingHit i hp
      (cleanLineSingle (t := t) (b := true) hd hs.balance.1 i hp)
    exact ⟨⟨hi.1.le,hi.2⟩,ho.1,Or.inr ho.2⟩
end P23081
