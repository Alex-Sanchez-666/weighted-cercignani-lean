import DepartureState
open MeasureTheory Real Set
namespace P23081
variable {s k : ℕ} {ι κ : Type} {b : Bool} {d t : ℝ} {hd : 0 < d} {X : ℝ → GasTuple s}

variable {x : GasTuple s} {L : Set (GasTuple s)} {r u : ℝ} {p q : GasTuple (k+1)}

variable {h : R3 → ℝ} {T e A B : ℝ} {f : GasField}

theorem jointIntercept (X : ℝ → GasTuple s) (r : ℝ) (p : GasTuple k) :
    intercept r (phasePos (joinedLine X r p)) (phaseVel (joinedLine X r p)) =
      tupleJoin (toIntercept r (X r),p) := by
  funext i
  obtain ⟨l,rfl⟩ := (tupleOrder s k).surjective i
  cases l <;> simp [intercept,phasePos,phaseVel,joinedLine,tupleJoinLeft,tupleJoinRight,
    toIntercept,atImpact,travel,back]

def safeExtensions (d : ℝ) (L : Set (GasTuple s)) (k : ℕ) :=
  ∀ᵐ p : GasTuple k, ∀ l ∈ L, RegularRay d (tupleJoin (l,p))

theorem SegmentedTrack.forwardCover (hs : SegmentedTrack d t x X L) (hd : 0 < d)
    (ht : 0 < t) (hw : CloudWindow h T e A B f) (he : safeExtensions d L (k+1))
    (i : Option (FlightLabel L k)) :
    ∀ᵐ p, p ∈ (hs.family hd k true).zone i →
      (hs.family hd k true).density hw hs.balance.1 i p ≠ 0 →
      ∃ j q, passage (hs.family hd k true) (hs.family hd k false) i j p q := by
  filter_upwards [he] with p hf
  intro hp hn
  let u := (hs.family hd k true).time i p
  let z := joinedLine X u p
  obtain ⟨hu,ho,ha⟩ := hs.sourceState hd ht hw hp hn
  have hr : RegularRay d (intercept u (phasePos z) (phaseVel z)) := by
    unfold z
    rw [jointIntercept]
    exact hf _ (hs.lines _ ⟨hu.1,hu.2.le⟩)
  obtain ⟨l,hl⟩ := codeExists (a := ⟨u,phasePos z,phaseVel z⟩) (T := t) hd hu.2 ho hr
  obtain ⟨r,q,hc,hg⟩ := hs.forwardMark hd hu.1 ha hl.route
  obtain ⟨j,hj,hj'⟩ := hs.closeLabel hd (hu.1.trans_lt (InternalRoute.route hg).strictTime) hc
  exact ⟨j,q,hs.makePassage hd hp hj (by rwa [hj'])⟩
end P23081
