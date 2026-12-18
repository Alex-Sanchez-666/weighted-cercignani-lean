import PeakProfiles
import PowerLogGrowth
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}
variable {P : ℝ → ℝ}

lemma peak_dip_model (d : ℕ) :
    Tendsto (fun n => peakPrice d logRate (peakD n) / (peakD n)^2) atTop (𝓝 0) := by
  have hp := tendsto_inv_atTop_zero.comp peakD_out
  have hq := tendsto_inv_atTop_zero.comp
    ((powLog_growth (by norm_num : (0:ℝ)<1) (-1)).comp peakD_out)
  have hr : 0 < peakQ d - 2 := by unfold peakQ; linarith [show (0:ℝ) ≤ d by positivity]
  have ht := tendsto_inv_atTop_zero.comp
    ((tendsto_rpow_atTop hr).comp peakR_out)
  rw [← show (0:ℝ)+0+0 = 0 by norm_num]
  apply ((hp.add hq).add ht).congr'
  filter_upwards with n
  have h := peakR_pos n
  have hi := (peakR_gt n).trans_le (peakD_ge n)
  have hj := Real.log_pos hi
  simp only [comp_apply,powLog,Real.rpow_one,Real.rpow_neg_one,peakPrice,
    logRate,peakAdd,(peak_values d n).2.2]
  rw [Real.rpow_sub h,Real.rpow_neg h.le,Real.rpow_two]
  have hk : peakD n = peakR n ^ 2 := rfl
  have hm : 0 < peakD n := zero_lt_one.trans hi
  have hn := Real.rpow_pos_of_pos h (peakQ d)
  field_simp
  rw [hk]
  ring
end P23081.V3

