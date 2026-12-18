import PeakDip
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}
theorem peak_limits (hd : 2 ≤ d) :
    Tendsto (fun n => rawK d (peakB d) 1 (peakD n) / (peakD n)^2) atTop (𝓝 0) ∧
    Tendsto (fun n => rawK d (peakB d) 1 (peakR n) / (peakR n)^2) atTop atTop := by
  obtain ⟨⟨C,hC,hc⟩,⟨D,hD,hk⟩⟩ := (peak_rates hd).2.1
  constructor
  · have he := (peak_dip_model d).const_mul C
    rw [mul_zero] at he
    apply squeeze_zero _ _ he
    · intro n
      have hl := (peakR_gt n).le.trans (peakD_ge n)
      exact div_nonneg ((peak_profiles hd).2.1.pos _ hl).le (sq_nonneg _)
    intro n
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hc _ ((peakR_gt n).le.trans (peakD_ge n))) (sq_nonneg _)
  apply tendsto_atTop_mono _ (peakR_out.atTop_div_const hD)
  intro n
  have hr := peakR_gt n
  have hp := peakR_pos n
  have hj := hk _ hr.le
  rw [peakPrice,peakAdd,(peak_values d n).1,mul_one] at hj
  rw [div_le_div_iff₀ hD (by positivity)]
  linarith [mul_pos hp (log_rate_profile.pos _ hr.le)]

theorem peak_not_strong (hd : 2 ≤ d) {W : ℝ → ℝ} {H₀ : ℝ}
    (hw : Radial W) (h₀ : 0 < H₀) :
    ¬ Controls {f : Density d | Gas H₀ f} (coupled 1 (peakB d)) W := by
  intro h
  obtain ⟨ha,hk,_⟩ := peak_profiles hd
  have hg : -(d:ℝ) < 1 := by linarith [show (0:ℝ) ≤ d by positivity]
  obtain ⟨⟨c,hc,hg'⟩,_⟩ := ((peak_floor hd).ordinary_iff hg ha hk hw h₀).mp h
  have ht := (peak_limits hd).1.const_mul c
  rw [mul_zero] at ht
  obtain ⟨n,hn,hm⟩ := ((peakD_out.eventually hg').and
    (ht.eventually (gt_mem_nhds zero_lt_one))).exists
  rw [power,Real.rpow_two] at hn
  rw [← mul_div_assoc,div_lt_iff₀ (pow_pos ((peakR_pos n).trans_le (peakD_ge n)) _),one_mul] at hm
  exact hm.not_ge hn

theorem peak_exponential (hd : 2 ≤ d) (H₀ M : ℝ) {a : ℝ} (ha : 0 < a) :
    Controls {f : Density d | expGas H₀ a 1 M f} (coupled 1 (peakB d)) (fun _ => 1) := by
  obtain ⟨hi,_,hq⟩ := peak_profiles hd
  apply (peak_floor hd).exp_suffices hi hq unit_radial ha zero_lt_one (by norm_num) _ H₀ M
  apply easy_quotient
  apply Below.trans _ (peak_rates hd).2.2.2.below
  refine ⟨1,zero_lt_one,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ)] with r hr
  have hp := zero_lt_one.trans_le hr
  rw [power,Real.rpow_two,one_mul,peakPrice,id,sq]
  exact le_add_of_nonneg_right (mul_nonneg (by positivity) (peak_bounds d hp).1.le)
end P23081.V3

