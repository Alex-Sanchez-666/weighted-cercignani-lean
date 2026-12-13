import PhysicalBalance
open MeasureTheory Set Filter
namespace P23081
variable {s : ℕ} {d : ℝ}
def deepHistory (d : ℝ) : ℕ → (s : ℕ) → Set (GasTuple s)
  | 0,s => allBad d s ∪ extensionBad d s
  | k+1,s => lineBad d (childLift d (deepHistory d k (s+1)))

def deepBad (d : ℝ) (s : ℕ) := ⋃ k, deepHistory d k s

theorem deepHistoryNull (hd : 0 < d) (k s : ℕ) : volume (deepHistory d k s) = 0 := by
  induction k generalizing s with
  | zero => exact measure_union_null (allBadNull hd s) (extensionBadNull hd s)
  | succ k ih =>
    rw [deepHistory]
    exact lineBadNull (ae_all_iff.mpr (fun i => sweepImageAE (ih (s+1)) d i)) d

theorem deepBadNull (hd : 0 < d) (s : ℕ) : volume (deepBad d s) = 0 :=
  measure_iUnion_null fun k => deepHistoryNull hd k s

theorem deepLine {z : GasTuple s} (hz : z ∉ deepBad d s) :
    z ∉ lineBad d (childLift d (deepBad d (s+1))) := by
  intro hh
  obtain ⟨m,hm⟩ := mem_iUnion.mp hh
  have hu (x : GasTuple s) (hx : ∀ k, childLift d (deepHistory d k (s+1)) x) :
      childLift d (deepBad d (s+1)) x := by
    intro i
    filter_upwards [ae_all_iff.mpr (fun k => hx k i)] with w hw
    filter_upwards [ae_all_iff.mpr hw] with v hv
    intro ha
    obtain ⟨b,y,⟨hy,ht⟩,he⟩ := mem_iUnion.mp ha
    obtain ⟨k,hk⟩ := mem_iUnion.mp hy
    exact hv k (mem_iUnion.mpr ⟨b,y,⟨hk,ht⟩,he⟩)
  obtain ⟨k,hk⟩ := preRaysFamily hu d m z hm
  exact hz (mem_iUnion.mpr ⟨k+1,mem_iUnion.mpr ⟨m,hk⟩⟩)
end P23081
