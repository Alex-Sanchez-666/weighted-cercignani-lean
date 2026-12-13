import FiniteJoin
open MeasureTheory Real Set Filter
namespace P23081
variable {s : ℕ} {d t : ℝ} {x : GasTuple s}

structure SegmentedTrack (d t : ℝ) (x : GasTuple s) (X : ℝ → GasTuple s)
    (L : Set (GasTuple s)) : Prop where
  balance : BalanceTrack d t x X
  children : ∀ᵐ r ∂volume.restrict (Ioc 0 t), ∀ i : Fin s, ∀ᵐ w : R3, ∀ᵐ n ∂surface,
    attachParticle d (X r) i w n ∈ stableDomain d (s+1) r
  finish : X t = x
  finite : L.Finite
  lines : ∀ r ∈ Icc 0 t, toIntercept r (X r) ∈ L
  prefixPath : ∀ r ∈ Ioc 0 t, phaseRoute d 0 (X 0) r (X r)

theorem segmentedTrackExists (hd : 0 < d) (ht : 0 < t) (hx : x ∈ stableDomain d s t)
    (hc : x ∈ closedTuple d s) : ∃ X L, SegmentedTrack d t x X L := by
  obtain ⟨ha,r,hr⟩ := hx.resolve_right (fun h => h hc)
  obtain ⟨l,hl⟩ := ha.resolve_left ht.ne'
  have hh := (ValidCode.route hl).reverse t
  change Route d (t-t) _ _ (t-0) _ (- -((packSector s x).2.2)) at hh
  rw [sub_self,sub_zero,neg_neg] at hh
  have hu : intercept (r+t-t) (packSector s x).2.1 (-(packSector s x).2.2) ∉
      lineBad d (childLift d (allBad d (s+1))) := by
    rw [add_sub_cancel_right]; exact stableLine hr
  obtain ⟨u,hf⟩ := hh.finiteTrack le_rfl hd hu
  obtain ⟨hm,hstart,hp,hb⟩ := hf.selected
  obtain ⟨L,hL,hline⟩ := hf.lines
  refine ⟨u,L,⟨hm,hp,hb.mono fun _ h => h.1⟩,?_,hf.finish,hL,hline,?_⟩
  · rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    filter_upwards [hb,ae_restrict_mem measurableSet_Ioo] with a ha hu
    exact ha.2.stable hd ha.1 hu.1
  intro a ha
  rw [hstart]
  exact hf.prefixPath a ha

theorem SegmentedTrack.incoming {X : ℝ → GasTuple s} {L : Set (GasTuple s)}
    (hh : SegmentedTrack d t x X L) (hd : 0 < d) (ht : 0 < t) (f : GasField) :
    incomingWeight f d t (packSector s x) = incomingWeight f d 0 (packSector s (X 0)) := by
  have hr := hh.prefixPath t ⟨ht,le_rfl⟩
  rw [hh.finish] at hr
  refine (Route.incoming hr hd f).trans ?_
  simp only [incomingWeight,if_true]
  rfl
end P23081
