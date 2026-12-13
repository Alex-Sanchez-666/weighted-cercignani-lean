import EndpointFlux
open MeasureTheory Real Set
namespace P23081
variable {s k : ℕ} {ι κ : Type} {b : Bool} {d t : ℝ} {hd : 0 < d} {X : ℝ → GasTuple s}

structure PatchFamily (ι : Type) (k : ℕ) (hd : 0 < d) (X : ℝ → GasTuple s) (t : ℝ) (b : Bool) where
  patch : ι → ContactPatch s k b
  track : ∀ i, (patch i).onTrack hd X
  inside : ∀ i p, p ∈ (patch i).region d → (patch i).clock hd p ∈ Ioo 0 t
  unique : ∀ i j p, p ∈ (patch i).region d → p ∈ (patch j).region d →
    (patch i).clock hd p = (patch j).clock hd p → i = j

noncomputable def PatchFamily.time (U : PatchFamily ι k hd X t b) :
    Option ι → GasTuple (k+1) → ℝ
  | none => fun _ => if b then 0 else t
  | some i => (U.patch i).clock hd

def PatchFamily.zone (U : PatchFamily ι k hd X t b) : Option ι → Set (GasTuple (k+1))
  | none => univ
  | some i => (U.patch i).region d

def passage (P : PatchFamily ι k hd X t true) (Q : PatchFamily κ k hd X t false) :
    Option ι → Option κ → GasTuple (k+1) → GasTuple (k+1) → Prop
  | none, none => uncutEvent d X t
  | none, some j => firstEvent hd X (Q.patch j)
  | some i, none => lastEvent hd X t (P.patch i)
  | some i, some j => adjacentEvent hd X (P.patch i) (Q.patch j)

variable {P : PatchFamily ι k hd X t true} {Q : PatchFamily κ k hd X t false}
    {p q z : GasTuple (k+1)}

theorem passage.pair (hx : Measurable X) (P : PatchFamily ι k hd X t true)
    (Q : PatchFamily κ k hd X t false) (i : Option ι) (j : Option κ) :
    PartialPair d (passage P Q i j) := by
  cases i <;> cases j
  · exact uncutPair hd hx t
  · exact firstPair hx (Q.track _)
  · exact lastPair hx (P.track _) t
  exact adjacentPair hx (P.track _) (Q.track _)

theorem passage.bounds {i : Option ι} {j : Option κ} (h : passage P Q i j p q) :
    p ∈ P.zone i ∧ q ∈ Q.zone j ∧ betweenContacts d X (P.time i p) p (Q.time j q) q := by
  cases i <;> cases j
  · exact ⟨mem_univ _,mem_univ _,h⟩
  · exact ⟨mem_univ _,h.1,h.2⟩
  · exact ⟨h.1,mem_univ _,h.2.2⟩
  exact ⟨h.1,h.2.1,h.2.2.2⟩
end P23081
