import ExtensionHistory
open MeasureTheory Real Set Filter
namespace P23081
variable {s k : ℕ} {d t : ℝ} {x : GasTuple s} {X : ℝ → GasTuple s} {L : Set (GasTuple s)}

theorem SegmentedTrack.lineSafe (h : SegmentedTrack d t x X L) (hd : 0 < d) (ht : 0 < t)
    {a : ℝ} (ha : sweepRay a x ∉ extensionBad d s) {u : ℝ} (hu : u ∈ Icc 0 t) :
    extendibleLine d (toIntercept u (X u)) := by
  have he := extensionTransfer (h.suffix hd ht hu) hd (R := a+t) (by
    rw [add_sub_cancel_right]; exact ha)
  have hh : toIntercept u (X u) = intercept u (phasePos (X u)) (phaseVel (X u)) := by
    funext i; simp [toIntercept,travel,back,intercept,phasePos,phaseVel]
  rwa [hh]

theorem SegmentedTrack.safeLines (h : SegmentedTrack d t x X L) (hd : 0 < d) (ht : 0 < t)
    {a : ℝ} (ha : sweepRay a x ∉ extensionBad d s) :
    ∃ M, SegmentedTrack d t x X M ∧ ∀ k, safeExtensions d M k := by
  let M := L ∩ {z | extendibleLine d z}
  have hf : M.Finite := h.finite.subset inter_subset_left
  refine ⟨M,⟨h.balance,h.children,h.finish,hf,fun r hr =>
    ⟨h.lines r hr,h.lineSafe hd ht ha hr⟩,h.prefixPath⟩,?_⟩
  intro k
  letI : Fintype M := hf.fintype
  filter_upwards [ae_all_iff.mpr (fun z : M => z.property.2 k)] with p hp
  exact fun l hl => hp ⟨l,hl⟩
end P23081
