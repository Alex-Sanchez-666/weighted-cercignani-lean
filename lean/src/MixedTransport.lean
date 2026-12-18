import MixedState
open MeasureTheory Real Set
namespace P23081
variable {s k N : ℕ} {d r t : ℝ} {x : GasTuple s} {i : Fin s} {w n : R3}
    {j : Fin (k+1)} {y : GasTuple k}

theorem mixedHit (hn : ‖n‖ = 1) (hv : 0 < inner ℝ ((x i).2-w) n)
    (hs : singleContact d (mixedState d x i w n j y) (obsIndex (k+1) i) (hidIndex s j)) :
    BinaryHit d (phasePos (mixedState d x i w n j y))
      (phaseVel (mixedBefore d x i w n j y)) (phaseVel (mixedState d x i w n j y))
      (obsIndex (k+1) i) (hidIndex s j) n := by
  refine ⟨?_,hn,?_,?_,?_,?_,mixedOther,hs⟩
  · simp [obsIndex,hidIndex]
  · simp [phasePos,mixedState,obsIndex,hidIndex,tupleJoinLeft,tupleJoinRight,insertPartner]
  all_goals
    simp only [phaseVel,mixedBefore,mixedState,obsIndex,hidIndex,tupleJoinLeft,
      tupleJoinRight,insertPartner,Fin.insertNth_apply_same,parentAtHit,partnerAtHit,if_true]
  · exact kickIncoming hn hv.ne'
  · rw [restoreKick _ _ _ hn hv]; abel
  rw [restoreKick _ _ _ hn hv]; abel

def phaseRoute (d r : ℝ) (a : GasTuple N) (t : ℝ) (z : GasTuple N) :=
  Route d r (phasePos a) (phaseVel a) t (phasePos z) (phaseVel z)

theorem mixedTransport (hd : 0 < d) (hr : 0 < r) (hn : ‖n‖ = 1)
    (hv : 0 < inner ℝ ((x i).2-w) n)
    (hs : singleContact d (mixedState d x i w n j y) (obsIndex (k+1) i) (hidIndex s j))
    {z : GasTuple (k+1+s)} (h : phaseRoute d r (mixedState d x i w n j y) t z) (f : GasField) :
    incomingWeight f d t (packSector _ z) = partnerTrace f d r x i w n j y := by
  have he := Route.transportHit h hd hr (mixedHit hn hv hs) f
  rw [← mixedPosition] at he
  exact he
end P23081
