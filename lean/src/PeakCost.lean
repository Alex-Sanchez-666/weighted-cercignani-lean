import PeakBackground
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}
variable {q : Kernel} {L : ℝ → ℝ} {r : ℝ}

def peakPrice (d : ℕ) (L : ℝ → ℝ) (r : ℝ) := r * L r + peakAdd d r

lemma PeakProbe.extra (h : PeakProbe q L) (hr : 1 ≤ r) (d : ℕ) :
    peakAdd d r ≤ 16*(r*(peakAdd d r * ∫ θ in peakI r, q r θ)) ∧
    r*(peakAdd d r * ∫ θ in peakI r, q r θ) ≤ peakAdd d r := by
  have hp := zero_lt_one.trans_le hr
  have ha : 0 < peakAdd d r := mul_pos (by positivity) (peak_bounds d hp).1
  have hi := peak_cont_int r (h.cont r hr)
  have hl := setIntegral_mono_on
    (peak_cont_int r (show Continuous (fun _ : ℝ => (1:ℝ)/8) from continuous_const)) hi
    (peakI_meas r) (fun _ ht => (h.inner r hr _ ht).1)
  have hu := setIntegral_mono_on hi
    (peak_cont_int r (show Continuous (fun _ : ℝ => (1:ℝ)) from continuous_const))
    (peakI_meas r) (fun _ ht => (h.inner r hr _ ht).2)
  rw [peak_const hr] at hl hu
  field_simp at hl hu
  constructor <;> linarith [mul_le_mul_of_nonneg_left hl ha.le,mul_le_mul_of_nonneg_left hu ha.le]

theorem PeakProbe.price (h : PeakProbe q L) (hd : 2 ≤ d) :
    RayCmp (rawQ d (peakB d) q 1) (peakPrice d L) := by
  have he (r : ℝ) (hr : 1 ≤ r) :
      rawQ d (peakB d) q 1 r =
        r*baseInt d (q r) + r*(peakAdd d r * ∫ θ in peakI r, q r θ) := by
    have ha := peak_angular hd (zero_lt_one.trans_le hr)
    rw [rawQ,Real.rpow_one,polar_int_eq d ha.meas ha.nonneg,
      (peak_split d r (h.cont r hr)).2,mul_add]
  obtain ⟨⟨C,hC,hc⟩,⟨D,hD,hd'⟩⟩ := h.background d
  constructor
  · refine ⟨C+1,by positivity,?_⟩
    intro r hr
    have hp := zero_lt_one.trans_le hr
    have ha : 0 < peakAdd d r := mul_pos (by positivity) (peak_bounds d hp).1
    rw [he r hr,peakPrice]
    linarith only [(h.extra hr d).2,mul_le_mul_of_nonneg_left (hc r hr) hp.le,
      mul_pos hC ha,mul_pos hp (h.pos r hr)]
  refine ⟨D+16,by positivity,?_⟩
  intro r hr
  have hp := zero_lt_one.trans_le hr
  have ha : 0 < peakAdd d r := mul_pos (by positivity) (peak_bounds d hp).1
  have hb : 0 < baseInt d (q r) := pos_of_mul_pos_right ((h.pos r hr).trans_le (hd' r hr)) hD.le
  have hj := (h.extra hr d).1
  rw [he r hr,peakPrice]
  have ht := pos_of_mul_pos_right (ha.trans_le hj) (by norm_num)
  linarith only [hj,mul_le_mul_of_nonneg_left (hd' r hr) hp.le,mul_pos hp hb,mul_pos hD ht]
end P23081.V3

