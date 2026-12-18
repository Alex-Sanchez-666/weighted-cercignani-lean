import RouteTransport
open MeasureTheory Real Set
namespace P23081
variable {s k N : ℕ} {d : ℝ}

def phasePos (z : GasTuple N) := fun i => (z i).1
def phaseVel (z : GasTuple N) := fun i => (z i).2

def singleContact (d : ℝ) (z : GasTuple N) (i j : Fin N) :=
  ∀ a b, a ≠ b → ¬ (a = i ∧ b = j) → ¬ (a = j ∧ b = i) → d < ‖(z a).1-(z b).1‖

def obsIndex (k : ℕ) (i : Fin s) := tupleOrder s k (.inl i)
def hidIndex (s : ℕ) (j : Fin k) := tupleOrder s k (.inr j)

noncomputable def mixedState (d : ℝ) (x : GasTuple s) (i : Fin s) (w n : R3)
    (j : Fin (k+1)) (y : GasTuple k) :=
  tupleJoin (x,insertPartner j ((x i).1-d • n,w) y)

noncomputable def mixedBefore (d : ℝ) (x : GasTuple s) (i : Fin s) (w n : R3)
    (j : Fin (k+1)) (y : GasTuple k) :=
  tupleJoin (parentAtHit x i w n,insertPartner j (partnerAtHit d x i w n) y)

variable {x : GasTuple s} {i : Fin s} {w n : R3} {j : Fin (k+1)} {y : GasTuple k}

theorem mixedPosition (d : ℝ) (x : GasTuple s) (i : Fin s) (w n : R3)
    (j : Fin (k+1)) (y : GasTuple k) :
    phasePos (mixedBefore d x i w n j y) = phasePos (mixedState d x i w n j y) := by
  funext a
  obtain ⟨l,rfl⟩ := (tupleOrder s (k+1)).surjective a
  cases l with
  | inl l => simp [phasePos,mixedBefore,mixedState,tupleJoinLeft,parentAtHit]
  | inr l =>
    cases l using Fin.succAboveCases j <;>
      simp [phasePos,mixedBefore,mixedState,tupleJoinRight,insertPartner,partnerAtHit]

theorem mixedUnchanged (h : inner ℝ ((x i).2-w) n < 0) :
    mixedBefore d x i w n j y = mixedState d x i w n j y := by
  have hk : backwardKick (x i).2 w n = 0 := by rw [backwardKick,if_neg (not_lt.mpr h.le)]
  have hp : parentAtHit x i w n = x := by funext l; simp [parentAtHit,hk]
  simp [mixedBefore,mixedState,hp,partnerAtHit,hk]

theorem mixedOther (l : Fin (k+1+s)) (ho : l ≠ obsIndex (k+1) i) (hh : l ≠ hidIndex s j) :
    phaseVel (mixedState d x i w n j y) l = phaseVel (mixedBefore d x i w n j y) l := by
  obtain ⟨r,rfl⟩ := (tupleOrder s (k+1)).surjective l
  cases r with
  | inl r =>
    have hr : r ≠ i := by rintro rfl; exact ho rfl
    simp [phaseVel,mixedState,mixedBefore,tupleJoinLeft,parentAtHit,hr]
  | inr r =>
    cases r using Fin.succAboveCases j with
    | x => exact False.elim (hh rfl)
    | p r => simp [phaseVel,mixedState,mixedBefore,tupleJoinRight,insertPartner]
end P23081
