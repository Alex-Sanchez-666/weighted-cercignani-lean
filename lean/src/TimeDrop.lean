import TimeRise
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

namespace TimeMesh
variable {a b : ℝ} {H : ℝ → ℝ}

def descent (H : ℝ → ℝ) (a b : ℝ) (n : ℕ) :=
  ∑ i ∈ Finset.range (n+1), max (H (edge a b n i)-H (edge a b n (i+1))) 0

lemma descent_nonneg (H : ℝ → ℝ) (a b : ℝ) (n : ℕ) : 0 ≤ descent H a b n :=
  Finset.sum_nonneg fun _ _ => le_max_right _ _

lemma net (H : ℝ → ℝ) (a b : ℝ) (n : ℕ) :
    descent H a b n = H a-H b + rise H a b n := by
  rw [← sub_eq_iff_eq_add,descent,rise,← Finset.sum_sub_distrib]
  calc
    _ = ∑ i ∈ Finset.range (n+1), (H (edge a b n i)-H (edge a b n (i+1))) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [max_def]; split_ifs <;> linarith
    _ = _ := by simpa using Finset.sum_range_sub' (fun i => H (edge a b n i)) (n+1)

lemma descent_limit (h : a < b) (hf : Falling H a b)
    (hc : AbsolutelyContinuousOnInterval H a b) :
    Tendsto (descent H a b) atTop (𝓝 (H a-H b)) := by
  have hs := (tendsto_const_nhds (x:=H a-H b)).add (rise_vanish h hf hc)
  rw [add_zero] at hs
  exact hs.congr' (Eventually.of_forall fun n => (net H a b n).symm)

lemma decreases (h : a ≤ b) (hf : Falling H a b)
    (hc : AbsolutelyContinuousOnInterval H a b) : H b ≤ H a := by
  rcases h.eq_or_lt with rfl|h
  · exact le_rfl
  exact sub_nonneg.mp (ge_of_tendsto (descent_limit h hf hc)
    (Eventually.of_forall fun n => descent_nonneg H a b n))

def rateDown (H : ℝ → ℝ) (a b : ℝ) (n i : ℕ) := ENNReal.ofReal (-speed H a b n i)

lemma drop_grid (h : a < b) (H : ℝ → ℝ) (n : ℕ) :
    (∫⁻ x in Ioc a b, grid a b n (rateDown H a b n) x) = ENNReal.ofReal (descent H a b n) := by
  rw [grid_int h,descent,ENNReal.ofReal_sum_of_nonneg (fun _ _ => le_max_right _ _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hp := width h n
  rw [rateDown,← ENNReal.ofReal_mul' hp.le,speed,neg_mul,div_mul_cancel₀ _ hp.ne',neg_sub]
  simp

end TimeMesh

end P23081.V3

