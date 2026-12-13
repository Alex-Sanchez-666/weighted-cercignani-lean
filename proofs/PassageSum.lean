import PassageMass
open MeasureTheory Real Set
namespace P23081
variable {s k : ℕ} {ι κ : Type} {b : Bool} {d t : ℝ} {hd : 0 < d} {X : ℝ → GasTuple s}

variable {h : R3 → ℝ} {T e A B : ℝ} {f : GasField}

variable {P : PatchFamily ι k hd X t true} {Q : PatchFamily κ k hd X t false}
    {p q z : GasTuple (k+1)}

variable [Countable ι] [Countable κ]

theorem passage.sum (hw : CloudWindow h T e A B f) (hx : Measurable X)
    (P : PatchFamily ι k hd X t true) (Q : PatchFamily κ k hd X t false) :
    (∑' j, ∫⁻ q in {q | ∃ i p, passage P Q i j p q}, Q.density hw hx j q) =
    (∑' i, ∫⁻ p in {p | ∃ j q, passage P Q i j p q}, P.density hw hx i p) := by
  have hs (i) : (∫⁻ p in {p | ∃ j q, passage P Q i j p q}, P.density hw hx i p) =
      ∑' j, ∫⁻ p in {p | ∃ q, passage P Q i j p q}, P.density hw hx i p := by
    rw [← lintegral_iUnion (fun j => (passage.pair hx P Q i j).source hd) ?_]
    · simp only [setOf_exists]
    intro j l hj
    apply disjoint_left.mpr
    rintro p ⟨q,h⟩ ⟨z,g⟩
    exact hj (h.next g).1
  have ht (j) : (∫⁻ q in {q | ∃ i p, passage P Q i j p q}, Q.density hw hx j q) =
      ∑' i, ∫⁻ q in {q | ∃ p, passage P Q i j p q}, Q.density hw hx j q := by
    rw [← lintegral_iUnion (fun i => (passage.pair hx P Q i j).target hd) ?_]
    · simp only [setOf_exists]
    intro i l hi
    apply disjoint_left.mpr
    rintro q ⟨p,h⟩ ⟨z,g⟩
    exact hi (h.prev g).1
  simp_rw [hs,ht,passage.balance hw hx P Q]
  exact ENNReal.tsum_comm
end P23081
