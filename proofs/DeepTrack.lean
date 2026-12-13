import DeepDomain
open MeasureTheory Real Set Filter
namespace P23081
variable {s : ℕ} {d t : ℝ} {x : GasTuple s}

structure DeepTrack (d t : ℝ) (x : GasTuple s) (X : ℝ → GasTuple s)
    (L : Set (GasTuple s)) : Prop where
  segments : SegmentedTrack d t x X L
  safe : ∀ k, safeExtensions d L k
  children : ∀ᵐ r ∂volume.restrict (Ioc 0 t), ∀ i : Fin s, ∀ᵐ w : R3, ∀ᵐ n ∂surface,
    attachParticle d (X r) i w n ∈ deepDomain d (s+1) r

theorem deepTrackExists (hd : 0 < d) (ht : 0 < t) (hx : x ∈ deepDomain d s t)
    (hc : x ∈ closedTuple d s) : ∃ X L, DeepTrack d t x X L := by
  obtain ⟨ha,r,hr⟩ := hx.resolve_right (fun h => h hc)
  obtain ⟨l,hl⟩ := ha.resolve_left ht.ne'
  have hh := (ValidCode.route hl).reverse t
  change Route d (t-t) _ _ (t-0) _ (- -((packSector s x).2.2)) at hh
  rw [sub_self,sub_zero,neg_neg] at hh
  have hu : intercept (r+t-t) (packSector s x).2.1 (-(packSector s x).2.2) ∉
      lineBad d (childLift d (deepBad d (s+1))) := by
    rw [add_sub_cancel_right]; exact deepLine hr
  obtain ⟨u,hf⟩ := hh.finiteTrack le_rfl hd hu
  obtain ⟨hm,hstart,hp,hb⟩ := hf.selected
  obtain ⟨L,hL,hline⟩ := hf.lines
  have hd' : ∀ᵐ a ∂volume.restrict (Ioc 0 t), ∀ i : Fin s, ∀ᵐ w : R3, ∀ᵐ n ∂surface,
      attachParticle d (u a) i w n ∈ deepDomain d (s+1) a := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    filter_upwards [hb,ae_restrict_mem measurableSet_Ioo] with a ha hu
    exact ha.2.deep hd ha.1 hu.1
  have hs : SegmentedTrack d t x u L := by
    refine ⟨⟨hm,hp,hb.mono fun _ h => h.1⟩,?_,hf.finish,hL,hline,?_⟩
    · exact hd'.mono fun _ h i => (h i).mono fun _ g => g.mono fun _ hn => deepStable hn
    intro a ha
    rw [hstart]
    exact hf.prefixPath a ha
  have he : sweepRay r x ∉ extensionBad d s :=
    fun h => hr (mem_iUnion.mpr ⟨0,Or.inr h⟩)
  obtain ⟨M,hs',hm'⟩ := hs.safeLines hd ht he
  exact ⟨u,M,hs',hm',hd'⟩

theorem DeepTrack.balance {X : ℝ → GasTuple s} {L : Set (GasTuple s)}
    {h : R3 → ℝ} {T e A B : ℝ} {f : GasField}
    (hs : DeepTrack d t x X L) (hd : 0 < d) (ht : 0 < t) (hw : CloudWindow h T e A B f)
    (k : ℕ) :
    sliceMass (incomingWeight f d t) (k+1) x + cleanFlux hs.segments hd k f false =
    sliceMass (incomingWeight f d 0) (k+1) (X 0) + cleanFlux hs.segments hd k f true :=
  hs.segments.cleanBalance hd ht hw (hs.safe (k+1))
end P23081
