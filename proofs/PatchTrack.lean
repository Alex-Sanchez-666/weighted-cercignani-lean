import PatchClock
open MeasureTheory Real Set
namespace P23081
variable {s k : ℕ} {d : ℝ} {b : Bool} {X : ℝ → GasTuple s}
    {P : ContactPatch s k b} {p : GasTuple (k+1)}

def ContactPatch.onTrack (P : ContactPatch s k b) (hd : 0 < d) (X : ℝ → GasTuple s) :=
  ∀ p ∈ P.region d, X (P.clock hd p) P.i = (P.a + P.clock hd p • P.v,P.v)

theorem ContactPatch.onTrack.read {hd : 0 < d} (h : P.onTrack hd X) (hp : p ∈ P.region d) :
    let r := P.clock hd p
    ∃ w n y, (toIntercept r y,w,r,n) ∈ P.D ∧
      p = impactMap P.a P.v d P.j (toIntercept r y,w,r,n) ∧
      joinedLine X r p = mixedState d (X r) P.i w n P.j y := by
  obtain ⟨w,n,y,hh,he⟩ := P.readClock hd hp
  refine ⟨w,n,y,hh,he,?_⟩
  dsimp only [joinedLine,mixedState]
  have hx := congrArg Prod.fst (h _ hp)
  exact congrArg (fun z => tupleJoin (X (P.clock hd p),z))
    ((congrArg (atImpact (P.clock hd p)) he).trans (impactState P.j y hx))

theorem mixedCross {x : GasTuple s} {i : Fin s} {w n : R3} {j : Fin (k+1)}
    {y : GasTuple k} (hd : 0 < d) (hn : ‖n‖ = 1) :
    ¬ crossClear (hiddenColor s (k+1)) d (phasePos (mixedState d x i w n j y)) := by
  intro h
  have hh := h (obsIndex (k+1) i) (hidIndex s j) (by simp [hiddenColor,obsIndex,hidIndex])
  simp [phasePos,mixedState,obsIndex,hidIndex,tupleJoinLeft,tupleJoinRight,insertPartner,
    norm_smul,abs_of_pos hd,hn] at hh

theorem ContactPatch.onTrack.cross {hd : 0 < d} (h : P.onTrack hd X) (hp : p ∈ P.region d) :
    ¬ crossClear (hiddenColor s (k+1)) d (phasePos (joinedLine X (P.clock hd p) p)) := by
  obtain ⟨w,n,y,hh,_,he⟩ := h.read hp
  rw [he]
  exact mixedCross hd (P.valid.regular _ _ _ _ hh).2
end P23081
