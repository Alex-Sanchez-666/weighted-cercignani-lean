import SeparatedShells
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}
variable {r : ℝ}

theorem peak_profile (d : ℕ) : Profile (peakEnv d) := by
  refine ⟨peak_meas d,fun _ h => (peak_bounds d (zero_lt_one.trans_le h)).1,
    2^(peakQ d),Real.one_le_rpow (by norm_num) (peakQ_pos d).le,?_⟩
  intro x y hx hy hxy hyx
  have ha := zero_lt_one.trans_le hx
  have hb := zero_lt_one.trans_le hy
  apply ciSup_le
  intro n
  apply le_trans _ (mul_le_mul_of_nonneg_left (tent_le d n hb) (by positivity))
  have hp := peakR_pos n
  unfold peakTent
  rw [← Real.mul_rpow (by norm_num) (by positivity),mul_min_of_nonneg _ _ (by norm_num)]
  apply Real.rpow_le_rpow (by positivity) _ (peakQ_pos d).le
  refine le_min (min_le_of_left_le ?_) (min_le_of_right_le ?_)
  · rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hxy hp.le
  rw [← mul_div_assoc,div_le_div_iff₀ ha hb]
  linarith [mul_le_mul_of_nonneg_left hyx hp.le]

theorem peak_between (d n : ℕ) (hl : peakR n ≤ r) (hu : r ≤ peakR n^2) :
    peakEnv d r = (peakR n/r)^(peakQ d) := by
  have hn := peakR_pos n
  have hr := hn.trans_le hl
  apply le_antisymm
  · apply ciSup_le
    intro k
    have hk := peakR_pos k
    apply Real.rpow_le_rpow (by positivity) _ (peakQ_pos d).le
    rcases le_or_gt k n with h|h
    · exact min_le_of_right_le (div_le_div_of_nonneg_right (peakR_incr.monotone h) hr.le)
    apply min_le_of_left_le
    rw [div_le_div_iff₀ hk hr]
    have hp := peakR_incr.monotone (show n+1 ≤ k from h)
    rw [peakR_succ] at hp
    nlinarith [pow_le_pow_left₀ hr.le hu 2,le_mul_of_one_le_left hk.le (peakR_gt n).le]
  have ht := tent_le d n hr
  rw [peakTent,min_eq_right (by rw [div_le_div_iff₀ hr hn]; nlinarith)] at ht
  exact ht
end P23081.V3

