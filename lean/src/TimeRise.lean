import TimeShort
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

namespace TimeMesh
variable {a b κ ε : ℝ} {H : ℝ → ℝ}

def rise (H : ℝ → ℝ) (a b : ℝ) (n : ℕ) :=
  ∑ i ∈ Finset.range (n+1), max (H (edge a b n (i+1))-H (edge a b n i)) 0

lemma rise_nonneg (H : ℝ → ℝ) (a b : ℝ) (n : ℕ) : 0 ≤ rise H a b n :=
  Finset.sum_nonneg fun _ _ => le_max_right _ _

lemma rise_bound (h : a < b) (hk : 0 < κ) (H : ℝ → ℝ) (n : ℕ) :
    rise H a b n ≤ run H a b κ n H + κ*(b-a) := by
  have hp := width h n
  have he : κ*(b-a) = ∑ _ ∈ Finset.range (n+1), κ*tick a b n := by
    simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,tick]
    field_simp
  rw [he,run,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  simp only [bouts]
  split_ifs with hi
  · rw [dist_comm,Real.dist_eq]
    exact max_le ((le_abs_self _).trans (le_add_of_nonneg_right (by positivity))) (by positivity)
  · rw [dist_self,zero_add]
    exact max_le ((div_le_iff₀ hp).mp (not_lt.mp hi)) (by positivity)

lemma rise_vanish (h : a < b) (hf : Falling H a b)
    (hc : AbsolutelyContinuousOnInterval H a b) :
    Tendsto (rise H a b) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have hi := sub_pos.mpr h
  let κ := ε/2/(b-a)
  have hk : 0 < κ := by unfold κ; positivity
  filter_upwards [ac_run h hf hc hk (half_pos he)] with n hn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (rise_nonneg _ _ _ _)]
  exact (rise_bound h hk H n).trans_lt (by rw [show κ*(b-a) = ε/2 from div_mul_cancel₀ _ hi.ne']; linarith)

end TimeMesh

end P23081.V3

