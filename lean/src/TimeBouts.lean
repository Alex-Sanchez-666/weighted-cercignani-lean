import TimeGrid
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

namespace TimeMesh
variable {a b κ : ℝ} {n i : ℕ} {H : ℝ → ℝ}

def bouts (H : ℝ → ℝ) (a b κ : ℝ) (n : ℕ) : ℕ × (ℕ → ℝ × ℝ) :=
  (n+1,fun i => (edge a b n i,if κ < speed H a b n i then edge a b n (i+1) else edge a b n i))

def run (H : ℝ → ℝ) (a b κ : ℝ) (n : ℕ) (F : ℝ → ℝ) :=
  ∑ i ∈ Finset.range (n+1), dist (F ((bouts H a b κ n).2 i).1) (F ((bouts H a b κ n).2 i).2)

lemma bouts_valid (h : a < b) (H : ℝ → ℝ) (κ : ℝ) (n : ℕ) :
    bouts H a b κ n ∈ AbsolutelyContinuousOnInterval.disjWithin a b := by
  have hi (i : ℕ) : edge a b n i ≤ edge a b n (i+1) :=
    (mono h n).monotone (Nat.le_succ i)
  have hs (i : ℕ) :
      uIoc ((bouts H a b κ n).2 i).1 ((bouts H a b κ n).2 i).2 ⊆ span a b n i := by
    simp only [bouts]
    split_ifs
    · exact (uIoc_of_le (hi i)).subset
    · simp
  constructor
  · intro i hy
    obtain ⟨ha,hb⟩ := bounds h (show i ∈ Finset.range (n+1) from hy)
    simp only [bouts,uIcc_of_le h.le,mem_Icc]
    split_ifs <;> exact ⟨⟨ha,(hi i).trans hb⟩,by constructor <;> linarith [hi i]⟩
  intro i _ j _ hij
  exact (separate h n hij).mono (hs i) (hs j)

def mark (H : ℝ → ℝ) (a b κ : ℝ) (n i : ℕ) : ℝ≥0∞ :=
  if κ < speed H a b n i then 1 else 0

lemma mark_int (h : a < b) (H : ℝ → ℝ) (κ : ℝ) (n : ℕ) :
    (∫⁻ x in Ioc a b, grid a b n (mark H a b κ n) x) =
      ENNReal.ofReal (run H a b κ n id) := by
  rw [grid_int h,run,ENNReal.ofReal_sum_of_nonneg (fun _ _ => dist_nonneg)]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [mark,bouts,id_eq]
  split_ifs
  · rw [dist_comm,Real.dist_eq,step,abs_of_pos (width h n),one_mul]
  · simp

end TimeMesh

end P23081.V3

