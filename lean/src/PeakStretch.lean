import PeakLimits
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}
def peakStretch (d n : ℕ) := peakS d n / peakR n

lemma peak_stretch (d n : ℕ) :
    peakStretch d n = peakR n ^ (peakQ d)⁻¹ := by
  have h := peakR_pos n
  rw [peakStretch,peakS,Real.rpow_add h,Real.rpow_one,mul_div_cancel_left₀ _ h.ne']

lemma peak_stretch_pos (d n : ℕ) : 0 < peakStretch d n :=
  div_pos ((peakR_pos n).trans_le (peakS_range d n).1) (peakR_pos n)

lemma stretch_out (d : ℕ) : Tendsto (peakStretch d) atTop atTop := by
  simp_rw [show peakStretch d = (fun n => peakR n ^ (peakQ d)⁻¹) from funext (peak_stretch d)]
  exact (tendsto_rpow_atTop (inv_pos.mpr (peakQ_pos d))).comp peakR_out

lemma stretch_power (d n : ℕ) : peakStretch d n ^ (d+4) = peakR n := by
  have h := peakR_pos n
  rw [peak_stretch,← Real.rpow_natCast,← Real.rpow_mul h.le] 
  rw [show (↑(d+4) : ℝ) = peakQ d by simp [peakQ],inv_mul_cancel₀ (peakQ_pos d).ne',
    Real.rpow_one]

lemma peak_scales (d n : ℕ) :
    peakAdd d (peakR n) = peakStretch d n ^ (d+1) * peakAdd d (peakS d n) := by
  have hp := peakR_pos n
  have hg : peakS d n = peakStretch d n * peakR n := (div_mul_cancel₀ _ hp.ne').symm
  rw [peakAdd,peakAdd,(peak_values d n).1,(peak_values d n).2.1,hg,mul_one]
  have ht := stretch_power d n
  rw [show d+4 = d+1+3 by omega,pow_add] at ht
  calc
    _ = (peakStretch d n ^ (d+1) * peakStretch d n ^ 3) * peakR n ^ 2 := by rw [ht]; ring
    _ = _ := by field_simp
end P23081.V3

