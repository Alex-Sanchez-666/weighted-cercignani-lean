import PassageTotal
open MeasureTheory Real Set
namespace P23081
variable {s k : ℕ} {ι κ : Type} {b : Bool} {d t : ℝ} {hd : 0 < d} {X : ℝ → GasTuple s}

variable {h : R3 → ℝ} {T e A B : ℝ} {f : GasField}

variable [Countable ι] [Countable κ]

theorem CloudWindow.passageBalance (hw : CloudWindow h T e A B f) (hx : Measurable X)
    (P : PatchFamily ι k hd X t true) (Q : PatchFamily κ k hd X t false)
    (hs : ∀ i, ∀ᵐ p, p ∈ P.zone i → P.density hw hx i p ≠ 0 → ∃ j q, passage P Q i j p q)
    (ht : ∀ j, ∀ᵐ q, q ∈ Q.zone j → Q.density hw hx j q ≠ 0 → ∃ i p, passage P Q i j p q) :
    sliceMass (incomingWeight f d t) (k+1) (X t) + (∑' j, (Q.patch j).flux f d X) =
      sliceMass (incomingWeight f d 0) (k+1) (X 0) + (∑' i, (P.patch i).flux f d X) := by
  have hm (i) : MeasurableSet {p | ∃ j q, passage P Q i j p q} :=
    measurableSet_setOf.mpr (Measurable.exists fun j =>
      measurableSet_setOf.mp ((passage.pair hx P Q i j).source hd))
  have hn (j) : MeasurableSet {q | ∃ i p, passage P Q i j p q} :=
    measurableSet_setOf.mpr (Measurable.exists fun i =>
      measurableSet_setOf.mp ((passage.pair hx P Q i j).target hd))
  have he := passage.sum hw hx P Q
  have ha (i) := massCovered (P.zoneMeas i) (hm i)
    (by rintro p ⟨j,q,hp⟩; exact hp.bounds.1) (hs i)
  have hb (j) := massCovered (Q.zoneMeas j) (hn j)
    (by rintro q ⟨i,p,hq⟩; exact hq.bounds.2.1) (ht j)
  simp_rw [ha,hb] at he
  rw [P.total,Q.total] at he
  exact he
end P23081
