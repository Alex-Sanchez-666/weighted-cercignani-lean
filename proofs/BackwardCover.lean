import CleanPassage
open MeasureTheory Real Set
namespace P23081
variable {s k : ℕ} {ι κ : Type} {b : Bool} {d t : ℝ} {hd : 0 < d} {X : ℝ → GasTuple s}

variable {x : GasTuple s} {L : Set (GasTuple s)} {r u : ℝ} {p q : GasTuple (k+1)}

variable {h : R3 → ℝ} {T e A B : ℝ} {f : GasField}

theorem PatchFamily.arrivalDensity (Q : PatchFamily ι k hd X t false)
    (hw : CloudWindow h T e A B f) (hx : Measurable X) {j : Option ι} (hq : q ∈ Q.zone j) :
    Q.density hw hx j q = endpointWeight f d X (Q.time j q) q := by
  cases j with
  | none => rfl
  | some j =>
    let U := Q.patch j
    obtain ⟨w,n,y,hh,he,hs⟩ := (Q.track j).read hq
    obtain ⟨hr,hn⟩ := U.valid.regular _ _ _ _ hh
    have hv : inner ℝ ((X (U.clock hd q) U.i).2-w) n < 0 := by
      rw [Q.track j q hq]
      exact U.valid.side _ _ _ _ hh hr hn
    have hg : Q.density hw hx (some j) q =
        impactTrace f d X U.i (toIntercept (U.clock hd q) y,w,U.clock hd q,n) := by
      exact (congrArg (Q.density hw hx (some j)) he).trans
        ((hw.patchDensity hd hx U).choose_spec.2.1 _ hh)
    rw [hg,impactTraceEq hd f X U.i U.j,mixedTerminal hv]
    exact congrArg (fun z => incomingWeight f d (U.clock hd q) (packSector _ z)) hs.symm

theorem SegmentedTrack.backwardCover (hs : SegmentedTrack d t x X L) (hd : 0 < d)
    (ht : 0 < t) (hw : CloudWindow h T e A B f)
    {j : Option (FlightLabel L k)} (hq : q ∈ (hs.family hd k false).zone j)
    (hn : (hs.family hd k false).density hw hs.balance.1 j q ≠ 0) :
    ∃ i p, passage (hs.family hd k true) (hs.family hd k false) i j p q := by
  rw [PatchFamily.arrivalDensity _ hw _ hq] at hn
  have hr : 0 < (hs.family hd k false).time j q := by
    cases j with
    | none => exact ht
    | some j => exact ((hs.family hd k false).inside j q hq).1
  apply hs.passBackward hd ht hq
  by_contra hh
  exact hn (incomingNoRoute f hr hh)
end P23081
