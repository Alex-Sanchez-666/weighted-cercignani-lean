import RealizedContact
open MeasureTheory Real Set
namespace P23081
variable {s k : ℕ} {ι κ : Type} {b : Bool} {d t : ℝ} {hd : 0 < d} {X : ℝ → GasTuple s}

variable {r : ℝ} {p : GasTuple (k+1)} {i j : Fin (k+1+s)} {n : R3}
    {v w : Fin (k+1+s) → R3}

theorem mixedOrientation {z : Fin (k+1+s) → R3} (h : BinaryHit d z v w i j n)
    (hc : hiddenColor s (k+1) i ≠ hiddenColor s (k+1) j) :
    ∃ a : Fin s, ∃ l : Fin (k+1), ∃ m, BinaryHit d z v w (obsIndex (k+1) a) (hidIndex s l) m := by
  obtain ⟨a,rfl⟩ := (tupleOrder s (k+1)).surjective i
  obtain ⟨l,rfl⟩ := (tupleOrder s (k+1)).surjective j
  cases a with
  | inl a =>
    cases l with
    | inl l => simp [hiddenColor] at hc
    | inr l => exact ⟨a,l,n,h⟩
  | inr a =>
    cases l with
    | inl l => exact ⟨l,a,-n,h.swapPair⟩
    | inr l => simp [hiddenColor] at hc

theorem markedArrival (h : BinaryHit d (phasePos (joinedLine X r p))
    (phaseVel (joinedLine X r p)) w i j n)
    (hc : hiddenColor s (k+1) i ≠ hiddenColor s (k+1) j) : markedContact d X r p false := by
  obtain ⟨a,l,m,hh⟩ := mixedOrientation h hc
  refine ⟨a,l,m,hh.2.1,?_,?_,hh.2.2.2.2.2.2.2⟩
  · simpa only [phasePos,joinedLine,obsIndex,hidIndex,tupleJoinLeft,tupleJoinRight] using hh.2.2.1
  simpa only [phaseVel,joinedLine,obsIndex,hidIndex,tupleJoinLeft,tupleJoinRight,hitSign,
    Bool.false_eq_true,if_false] using hh.2.2.2.1

theorem markedDeparture (h : BinaryHit d (phasePos (joinedLine X r p))
    v (phaseVel (joinedLine X r p)) i j n)
    (hc : hiddenColor s (k+1) i ≠ hiddenColor s (k+1) j) : markedContact d X r p true := by
  obtain ⟨a,l,m,hh⟩ := mixedOrientation h hc
  refine ⟨a,l,m,hh.2.1,?_,?_,hh.2.2.2.2.2.2.2⟩
  · simpa only [phasePos,joinedLine,obsIndex,hidIndex,tupleJoinLeft,tupleJoinRight] using hh.2.2.1
  have hv := hh.reflection.symm ▸ neg_pos.mpr hh.2.2.2.1
  simpa only [phaseVel,joinedLine,obsIndex,hidIndex,tupleJoinLeft,tupleJoinRight,hitSign,if_true] using hv
end P23081
