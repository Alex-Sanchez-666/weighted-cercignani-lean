import DeepHistory
open MeasureTheory Real Set Filter
namespace P23081
variable {s : ℕ} {d t : ℝ} {x : GasTuple s}

def deepDomain (d : ℝ) : TreeDomain := fun s t =>
  {x | x ∈ incomingDomain d s t ∧ ∃ r, sweepRay r x ∉ deepBad d s} ∪ (closedTuple d s)ᶜ

theorem deepDomainAE (hd : 0 < d) (ht : 0 ≤ t) (s : ℕ) :
    ∀ᵐ x, x ∈ deepDomain d s t := by
  have hn : MeasurePreserving (fun x : R3 => -x) volume volume :=
    ⟨measurable_neg,Measure.map_neg_eq_self _⟩
  have hp := (MeasurePreserving.id (volume : Measure R3)).prod hn
  have he : MeasurePreserving (sweepRay (s := s) 0) volume volume := by
    have hh : sweepRay (s := s) 0 = fun z k => ((z k).1,-(z k).2) := by
      funext z k; simp [sweepRay,intercept]
    rw [hh]
    exact measurePreserving_pi (fun _ : Fin s => volume) (fun _ => volume)
      (f := fun _ => Prod.map id (fun x : R3 => -x)) (fun _ => hp)
  have hb : ∀ᵐ z, z ∉ deepBad d s := by rw [ae_iff]; simpa using deepBadNull hd s
  filter_upwards [fluxDomainAE hd ht s,he.quasiMeasurePreserving.ae hb] with x hx hu
  exact hx.imp_left (fun h => ⟨h,0,hu⟩)

theorem childLift.deep (ha : childLift d (deepBad d (s+1)) x) (hd : 0 < d)
    (hx : x ∈ permitted d s) (ht : 0 < t) (i : Fin s) :
    ∀ᵐ w : R3, ∀ᵐ n ∂surface, attachParticle d x i w n ∈ deepDomain d (s+1) t := by
  filter_upwards [ha i,cleanNormalAE hd hx i] with w hw hc
  obtain ⟨r,_,hr⟩ := radialAvoid hw
  filter_upwards [hr,hc] with n hn hu
  by_cases ho : attachParticle d x i w n ∈ closedTuple d (s+1)
  · obtain ⟨hv,b,he⟩ := sweepInverse hd hx hu ho r
    have hh : sweepRay r (attachParticle d x i w n) ∉ deepBad d (s+1) :=
      fun h => hn (mem_iUnion.mpr ⟨b,_,⟨h,hv⟩,he⟩)
    refine Or.inl ⟨?_,r,hh⟩
    by_contra hb
    have hf : attachParticle d x i w n ∉ fluxDomain d (s+1) t :=
      fun h => h.elim hb (fun h' => h' ho)
    have hstable : sweepRay r (attachParticle d x i w n) ∉ allBad d (s+1) :=
      fun h => hh (mem_iUnion.mpr ⟨0,Or.inl h⟩)
    have hreg : RegularRay d (sweepRay r (attachParticle d x i w n)) := by
      by_contra h
      exact hstable (mem_iUnion.mpr ⟨0,h⟩)
    exact sweepSafe hd hreg t (hu.failure hd hx ht hf).2.2
  exact Or.inr ho

theorem deepStable (hx : x ∈ deepDomain d s t) : x ∈ stableDomain d s t := by
  rcases hx with ⟨ha,r,hr⟩|ha
  · exact Or.inl ⟨ha,r,fun h => hr (mem_iUnion.mpr ⟨0,Or.inl h⟩)⟩
  exact Or.inr ha
end P23081
