import ForwardCover
open MeasureTheory Real Set
namespace P23081
variable {s k : ℕ} {ι κ : Type} {b : Bool} {d t : ℝ} {hd : 0 < d} {X : ℝ → GasTuple s}

variable {x : GasTuple s} {L : Set (GasTuple s)} {r u : ℝ} {p q : GasTuple (k+1)}

variable {h : R3 → ℝ} {T e A B : ℝ} {f : GasField}

noncomputable def cleanFlux (hs : SegmentedTrack d t x X L) (hd : 0 < d)
    (k : ℕ) (f : GasField) (b : Bool) :=
  ∑' i, ((hs.family hd k b).patch i).flux f d X

theorem SegmentedTrack.cleanBalance (hs : SegmentedTrack d t x X L) (hd : 0 < d)
    (ht : 0 < t) (hw : CloudWindow h T e A B f) (he : safeExtensions d L (k+1)) :
    sliceMass (incomingWeight f d t) (k+1) x + cleanFlux hs hd k f false =
    sliceMass (incomingWeight f d 0) (k+1) (X 0) + cleanFlux hs hd k f true := by
  letI : Fintype L := hs.finite.fintype
  have hh := hw.passageBalance hs.balance.1 (hs.family hd k true) (hs.family hd k false)
    (hs.forwardCover hd ht hw he)
    (fun _ => Filter.Eventually.of_forall fun _ hq hn => hs.backwardCover hd ht hw hq hn)
  rw [hs.finish] at hh
  exact hh
end P23081
