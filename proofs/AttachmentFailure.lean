import SingularRoute
open MeasureTheory Real Set Filter
namespace P23081
variable {s : ℕ} {d t : ℝ} {x : GasTuple s} {i : Fin s} {w n : R3}

def breaksBefore (d t : ℝ) (z : GasTuple s) : Prop :=
  ∃ u ∈ Ioo 0 t, ∃ y v, Route d 0 (fun k => (z k).1) (-(fun k => (z k).2)) u y v ∧
    SingularContact d y v

theorem cleanNormal.failure (hn : cleanNormal d x i w n) (hd : 0 < d)
    (hx : x ∈ permitted d s) (ht : 0 < t)
    (hf : attachParticle d x i w n ∉ fluxDomain d (s+1) t) :
    2 ≤ s ∧ attachParticle d x i w n ∈ closedTuple d (s+1) ∧
      breaksBefore d t (attachParticle d x i w n) := by
  have hc : attachParticle d x i w n ∈ closedTuple d (s+1) := by
    by_contra ha
    exact hf (Or.inr ha)
  have hs : 2 ≤ s := by
    by_contra h
    have he : s = 1 := by have hi := i.isLt; omega
    subst s
    exact hf (Or.inl (Or.inr ⟨[],loneAttach hd ht hn⟩))
  let z := packSector (s+1) (attachParticle d x i w n)
  exact ⟨hs,hc,singularBefore (a := ⟨0,z.2.1,-z.2.2⟩) hd ht (hn.outgoing hd hx hc)
    (fun h => hf (Or.inl (Or.inr h)))⟩

theorem attachPairAE (hd : 0 < d) (ht : 0 < t) (x : GasTuple 1) (i : Fin 1) :
    ∀ᵐ w : R3, ∀ᵐ n ∂surface, attachParticle d x i w n ∈ fluxDomain d 2 t := by
  filter_upwards [cleanNormalAE hd (lonePermitted d x) i] with w hw
  exact hw.mono fun n hn => Or.inl (Or.inr ⟨[],loneAttach hd ht hn⟩)

def safeAttachments (d t : ℝ) (x : GasTuple s) : Prop :=
  2 ≤ s → ∀ i : Fin s, ∀ᵐ w : R3, ∀ᵐ n ∂surface,
    cleanNormal d x i w n → attachParticle d x i w n ∈ closedTuple d (s+1) →
      ¬ breaksBefore d t (attachParticle d x i w n)

theorem safeAttachments.domain (hd : 0 < d) (ht : 0 < t) (hx : x ∈ permitted d s)
    (hs : safeAttachments d t x) (i : Fin s) :
    ∀ᵐ w : R3, ∀ᵐ n ∂surface, attachParticle d x i w n ∈ fluxDomain d (s+1) t := by
  by_cases hk : 2 ≤ s
  · filter_upwards [cleanNormalAE hd hx i,hs hk i] with w hw hh
    filter_upwards [hw,hh] with n hn ha
    by_contra hf
    obtain ⟨_,hc,hb⟩ := hn.failure hd hx ht hf
    exact ha hn hc hb
  have he : s = 1 := by have hi := i.isLt; omega
  subst s
  exact attachPairAE hd ht x i
end P23081
