import InternalProjection
open MeasureTheory Real Set
namespace P23081
variable {s k : ℕ} {r t d : ℝ} {X : ℝ → GasTuple s} {p q : GasTuple k}

def hiddenColor (s k : ℕ) (l : Fin (k+s)) : Bool :=
  Sum.elim (fun _ => false) (fun _ => true) ((tupleOrder s k).symm l)

theorem hiddenIff (s k : ℕ) (l : Fin (k+s)) :
    hiddenColor s k l = true ↔ ∃ a, hidIndex s a = l := by
  obtain ⟨i,rfl⟩ := (tupleOrder s k).surjective l
  cases i <;> simp [hiddenColor,hidIndex]

theorem hiddenInjective (s k : ℕ) : Function.Injective (hidIndex s (k := k)) :=
  (tupleOrder s k).injective.comp Sum.inr_injective

noncomputable def joinedLine (X : ℝ → GasTuple s) (t : ℝ) (p : GasTuple k) :=
  tupleJoin (X t,atImpact t p)

theorem joinedIntercept (X : ℝ → GasTuple s) (t : ℝ) (p : GasTuple k) :
    intercept t (phasePos (joinedLine X t p) ∘ hidIndex s)
      (phaseVel (joinedLine X t p) ∘ hidIndex s) = p := by
  funext i
  simp [intercept,phasePos,phaseVel,joinedLine,hidIndex,tupleJoinRight,atImpact,travel,back]

def betweenContacts (d : ℝ) (X : ℝ → GasTuple s) (r : ℝ) (p : GasTuple k)
    (t : ℝ) (q : GasTuple k) :=
  InternalRoute (hiddenColor s k) d r (phasePos (joinedLine X r p)) (phaseVel (joinedLine X r p))
    t (phasePos (joinedLine X t q)) (phaseVel (joinedLine X t q))

theorem betweenContacts.hidden (h : betweenContacts d X r p t q) : hiddenLink d p q := by
  have hh := InternalRoute.project h (hiddenInjective s k) (hiddenIff s k)
  exact ⟨_,_,_,_,_,_,hh,(joinedIntercept _ _ _).symm,(joinedIntercept _ _ _).symm⟩

theorem joinedRecover (X : ℝ → GasTuple s) (t : ℝ) (p q : GasTuple k)
    (ha : phasePos (joinedLine X t p) = phasePos (joinedLine X t q))
    (hb : phaseVel (joinedLine X t p) = phaseVel (joinedLine X t q)) : p = q := by
  have he := joinedIntercept X t p
  rw [ha,hb,joinedIntercept] at he
  exact he.symm
end P23081
