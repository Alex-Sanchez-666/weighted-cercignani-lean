import SectorZero
open MeasureTheory Real Set Filter
namespace P23081
variable {s : ℕ} {d t : ℝ} {x : GasTuple s}

theorem anchoredTrack (hd : 0 < d) (ht : 0 < t) (hx : x ∈ stableDomain d s t)
    (hc : x ∈ closedTuple d s) :
    ∃ u : ℝ → GasTuple s, BalanceTrack d t x u ∧
      (∀ᵐ r ∂volume.restrict (Ioo 0 t), childLift d (allBad d (s+1)) (u r)) ∧
      ∀ f, incomingWeight f d t (packSector s x) = incomingWeight f d 0 (packSector s (u 0)) := by
  obtain ⟨ha,r,hr⟩ := hx.resolve_right (fun h => h hc)
  obtain ⟨l,hl⟩ := ha.resolve_left ht.ne'
  have hh := (ValidCode.path hl).reverse t
  change RegularPath d (t-t) _ _ (t-0) _ (- -((packSector s x).2.2)) at hh
  rw [sub_self,sub_zero,neg_neg] at hh
  have hu : intercept (r+t-t) (packSector s x).2.1 (-(packSector s x).2.2) ∉
      lineBad d (childLift d (allBad d (s+1))) := by
    rw [add_sub_cancel_right]; exact stableLine hr
  obtain ⟨u,hm,hstart,hp,hb⟩ := hh.selected le_rfl hd hu
  refine ⟨u,⟨hm,hp,hb.mono fun _ h => h.1⟩,hb.mono fun _ h => h.2,?_⟩
  intro f
  rw [incomingCode hd f (z := packSector s x) hl,hstart]
  simp only [incomingWeight,if_true]
  rfl
end P23081
