import PatchFamily
open MeasureTheory Real Set
namespace P23081
variable {s k : ℕ} {ι κ : Type} {b : Bool} {d t : ℝ} {hd : 0 < d} {X : ℝ → GasTuple s}

variable {P : PatchFamily ι k hd X t true} {Q : PatchFamily κ k hd X t false}
    {p q z : GasTuple (k+1)}

theorem PatchFamily.identify (U : PatchFamily ι k hd X t b) {i j : Option ι}
    (hi : p ∈ U.zone i) (hj : p ∈ U.zone j) (he : U.time i p = U.time j p) : i = j := by
  cases i with
  | none =>
    cases j with
    | none => rfl
    | some j =>
      have hh := U.inside j p hj
      change (if b then 0 else t) = (U.patch j).clock hd p at he
      split at he
      · exact False.elim (hh.1.ne he)
      exact False.elim (hh.2.ne he.symm)
  | some i =>
    cases j with
    | none =>
      have hh := U.inside i p hi
      change (U.patch i).clock hd p = (if b then 0 else t) at he
      split at he
      · exact False.elim (hh.1.ne he.symm)
      exact False.elim (hh.2.ne he)
    | some j => exact congrArg some (U.unique i j p hi hj he)

theorem passage.nextBound {i : Option ι} {j l : Option κ} (h : passage P Q i j p q)
    (g : passage P Q i l p z) : Q.time j q ≤ Q.time l z := by
  cases l with
  | none =>
    cases j with
    | none => exact le_rfl
    | some j => exact (Q.inside _ _ h.bounds.2.1).2.le
  | some l =>
    exact InternalRoute.noEarlier h.bounds.2.2 (InternalRoute.route g.bounds.2.2) hd
      ((Q.track l).cross g.bounds.2.1)

theorem passage.prevBound {i l : Option ι} {j : Option κ} (h : passage P Q i j p q)
    (g : passage P Q l j z q) : P.time l z ≤ P.time i p := by
  cases l with
  | none =>
    cases i with
    | none => exact le_rfl
    | some i => exact (P.inside _ _ h.bounds.1).1.le
  | some l =>
    have hh := (InternalRoute.reverse h.bounds.2.2 0).noEarlier
      ((InternalRoute.route g.bounds.2.2).reverse 0) hd ((P.track l).cross g.bounds.1)
    simpa using hh

theorem passage.next {i : Option ι} {j l : Option κ} (h : passage P Q i j p q)
    (g : passage P Q i l p z) : j = l ∧ q = z := by
  have he := le_antisymm (h.nextBound g) (g.nextBound h)
  have hh := h.bounds.2.2
  rw [he] at hh
  have hz := hh.endUnique g.bounds.2.2 hd
  subst z
  exact ⟨Q.identify h.bounds.2.1 g.bounds.2.1 he,rfl⟩

theorem passage.prev {i l : Option ι} {j : Option κ} (h : passage P Q i j p q)
    (g : passage P Q l j z q) : i = l ∧ p = z := by
  have he := le_antisymm (g.prevBound h) (h.prevBound g)
  have hh := h.bounds.2.2
  rw [he] at hh
  have hz := hh.startUnique g.bounds.2.2 hd
  subst z
  exact ⟨P.identify h.bounds.1 g.bounds.1 he,rfl⟩
end P23081
