import RadialAvoid
open MeasureTheory Real Set Filter
namespace P23081
variable {s : ℕ} {d : ℝ}

def safeParent (d : ℝ) (x : GasTuple s) : Prop :=
  x ∈ permitted d s → ∀ i : Fin s, ∀ᵐ w : R3, ∀ᵐ n ∂surface,
    cleanNormal d x i w n → attachParticle d x i w n ∈ closedTuple d (s+1) →
      ∀ t : ℝ, ¬ breaksBefore d t (attachParticle d x i w n)

theorem safeParentAE (hd : 0 < d) (s : ℕ) :
    ∀ᵐ x : GasTuple s, safeParent d x := by
  filter_upwards [ae_all_iff.mpr (fun i : Fin s => sweepExceptionAE hd i)] with x hx
  intro hp i
  filter_upwards [hx i] with w hw
  obtain ⟨r,_,hr⟩ := radialAvoid hw
  filter_upwards [hr] with n hn
  intro hc ho
  obtain ⟨ht,b,he⟩ := sweepInverse hd hp hc ho r
  have hh : RegularRay d (sweepRay r (attachParticle d x i w n)) := by
    by_contra h
    exact hn (mem_iUnion.mpr ⟨b,_,⟨h,ht⟩,he⟩)
  exact sweepSafe hd hh

theorem safeParent.allTimes {x : GasTuple s} (ha : safeParent d x) (hx : x ∈ permitted d s)
    (t : ℝ) : safeAttachments d t x := by
  intro _ i
  filter_upwards [ha hx i] with w hw
  exact hw.mono fun n hn hc ho => hn hc ho t

theorem attachDomainAE (hd : 0 < d) (s : ℕ) :
    ∀ᵐ x : GasTuple s, x ∈ permitted d s → ∀ t > (0:ℝ), ∀ i : Fin s,
      ∀ᵐ w : R3, ∀ᵐ n ∂surface, attachParticle d x i w n ∈ fluxDomain d (s+1) t := by
  filter_upwards [safeParentAE hd s] with x ha
  exact fun hx t ht => (ha.allTimes hx t).domain hd ht hx
end P23081
