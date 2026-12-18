import CutIntegral
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {b : ℝ → ℝ} {γ : ℝ}

theorem Angular.kinetic_pos (h : Angular d b) (hc : positiveRatio (K (beta d b) γ)) :
    0 < γ := by
  by_contra! hg
  obtain ⟨C,hC,hu⟩ := (ratio_iff.mp hc).trans (h.profiles γ).2.shift_cmp.2
  have hz := h.vanish_log.eventually (gt_mem_nhds (by positivity : 0 < 1/C))
  obtain ⟨s,hs,hl,ht⟩ := (hu.and (hz.and (eventually_ge_atTop (1:ℝ)))).exists
  have hi := zero_lt_one.trans_le ht
  have hp := (positive_cost h.second h.nonzero hi).2
  rw [power,Real.rpow_two,rawK] at hs
  have hx := hs.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hp.le
    (Real.rpow_le_one_of_one_le_of_nonpos ht hg)) hC.le)
  have hk := (div_lt_div_iff₀ (sq_pos_of_pos hi) hC).mp hl
  linarith

lemma part_high {s θ : ℝ} (hs : 1 ≤ s) (ht : θ ∈ front) :
    logPart (s*θ) ≤ log (s*(π/2)) * countKick (s*θ) := by
  have hi := zero_lt_one.trans_le hs
  have hl := Real.log_nonneg (one_le_mul_of_one_le_of_one_le hs front_interval)
  rcases le_or_gt 1 (s*θ) with he|he
  · rw [logPart,max_eq_right he,countKick,min_eq_left (one_le_pow₀ he),mul_one]
    exact Real.log_le_log (zero_lt_one.trans_le he) (mul_le_mul_of_nonneg_left ht.2 hi.le)
  rw [logPart,max_eq_left he.le,Real.log_one]
  exact mul_nonneg hl (count_shape.nonneg _)

theorem Angular.log_ceiling (h : Angular d b) {s : ℝ} (hs : 1 ≤ s) :
    J (beta d b) s ≤ (1+2*log (s*(π/2))) * H (beta d b) s := by
  have hh : sumB (beta d b) s ≤ log (s*(π/2)) * H (beta d b) s := by
    rw [← count_value,angularValue,← integral_const_mul]
    apply integral_mono_ae (int_part h.second _) ((count_shape.integrable h _).const_mul _)
    filter_upwards [beta_ae d b] with θ hθ
    exact part_high hs hθ
  linarith only [hh,h.cut_upper (zero_le_one.trans hs)]

end P23081.V3

