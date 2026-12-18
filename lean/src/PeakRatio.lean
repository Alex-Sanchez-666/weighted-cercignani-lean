import PeakStretch
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}
def PeakContrast (d : ℕ) (P : ℝ → ℝ) :=
  ∃ C : ℝ, 0 < C ∧ ∀ n,
    peakStretch d n ^ (d+1) * P (peakS d n) ≤ C * P (peakR n) ∧
    P (peakR n) ≤ C * (peakStretch d n ^ (d+1) * P (peakS d n))

variable {P L : ℝ → ℝ}

theorem peak_contrast (h : RayCmp P (peakPrice d L))
    (hl : ∀ x : ℝ, 1 ≤ x → 0 < L x ∧ L x ≤ x) :
    PeakContrast d P := by
  obtain ⟨⟨C,hC,hc⟩,⟨D,hD,hd⟩⟩ := h
  have hh (x : ℝ) (hx : 1 ≤ x) (ht : 1 ≤ x*peakEnv d x) :
      peakAdd d x ≤ D * P x ∧ P x ≤ (2*C) * peakAdd d x := by
    have hp := zero_lt_one.trans_le hx
    obtain ⟨ha,hb⟩ := hl _ hx
    constructor
    · exact (le_add_of_nonneg_left (mul_pos hp ha).le).trans (hd _ hx)
    apply (hc _ hx).trans
    have hn := mul_le_mul_of_nonneg_left ht (sq_nonneg x)
    have hh := mul_le_mul_of_nonneg_left hb hp.le
    unfold peakPrice peakAdd
    linarith only [mul_le_mul_of_nonneg_left hn hC.le,mul_le_mul_of_nonneg_left hh hC.le]
  refine ⟨2*C*D,by positivity,?_⟩
  intro n
  have hr := (peakR_gt n).le
  have hs := (peakS_range d n).1
  obtain ⟨ha,hb⟩ := hh _ hr (by rw [(peak_values d n).1,mul_one]; exact hr)
  obtain ⟨he,hf⟩ := hh _ (hr.trans hs) (by
    rw [(peak_values d n).2.1,← div_eq_mul_inv]
    exact (one_le_div (peakR_pos n)).mpr hs)
  have hg := pow_pos (peak_stretch_pos d n) (d+1)
  rw [peak_scales d n] at ha hb
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hf hg.le,
      mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ 2*C)]
  linarith only [hb,mul_le_mul_of_nonneg_left he
    (by positivity : 0 ≤ 2*C*peakStretch d n^(d+1))]

theorem peak_both (hd : 2 ≤ d) :
    PeakContrast d (rawK d (peakB d) 1) ∧
    PeakContrast d (rawQ d (peakB d) (momentCost 1) 1) := by
  obtain ⟨_,hh,hq⟩ := peak_rates hd
  refine ⟨peak_contrast hh ?_,peak_contrast hq (fun _ hr => ⟨zero_lt_one.trans_le hr,le_rfl⟩)⟩
  intro x hx
  refine ⟨log_rate_profile.pos _ hx,?_⟩
  unfold logRate; linarith [log_le_sub_one_of_pos (zero_lt_one.trans_le hx)]
end P23081.V3

