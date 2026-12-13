import PatchDensity
open MeasureTheory Real Set
namespace P23081
variable {s k : ℕ} {ι κ : Type} {b : Bool} {d t : ℝ} {hd : 0 < d} {X : ℝ → GasTuple s}

variable {h : R3 → ℝ} {T e A B : ℝ} {f : GasField}

variable {P : PatchFamily ι k hd X t true} {Q : PatchFamily κ k hd X t false}
    {p q z : GasTuple (k+1)}

theorem passage.balance (hw : CloudWindow h T e A B f) (hx : Measurable X)
    (P : PatchFamily ι k hd X t true) (Q : PatchFamily κ k hd X t false)
    (i : Option ι) (j : Option κ) :
    (∫⁻ q in {q | ∃ p, passage P Q i j p q}, Q.density hw hx j q) =
      ∫⁻ p in {p | ∃ q, passage P Q i j p q}, P.density hw hx i p := by
  have hm := passage.pair hx P Q i j
  have ha : {p | ∃ q, passage P Q i j p q} ⊆ P.zone i := by
    rintro p ⟨q,hr⟩; exact hr.bounds.1
  have hb : {q | ∃ p, passage P Q i j p q} ⊆ Q.zone j := by
    rintro q ⟨p,hr⟩; exact hr.bounds.2.1
  cases i with
  | none =>
    cases j with
    | none => exact hw.uncutBalance hd hx t _
    | some j =>
      rw [Q.restrictDensity hw hx j (hm.target hd) hb]
      exact hw.firstBalance hx (Q.track j)
  | some i =>
    rw [P.restrictDensity hw hx i (hm.source hd) ha]
    cases j with
    | none => exact hw.lastBalance hx (P.track i) t
    | some j =>
      rw [Q.restrictDensity hw hx j (hm.target hd) hb]
      exact hw.adjacentCancel hx (P.track i) (Q.track j)
end P23081
