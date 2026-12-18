import PeakFloor
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}
structure PeakProbe (q : Kernel) (L : ℝ → ℝ) : Prop where
  cont : ∀ r, 1 ≤ r → Continuous (q r)
  pos : ∀ r, 1 ≤ r → 0 < L r
  nn : ∀ r, 1 ≤ r → ∀ θ ∈ front, 0 ≤ q r θ
  above : ∃ C : ℝ, 0 < C ∧ ∀ r, 1 ≤ r → ∀ θ ∈ front, q r θ ≤ C * L r
  mid : ∀ r, 1 ≤ r → ∀ θ ∈ midFront, L r ≤ 9 * q r θ
  inner : ∀ r, 1 ≤ r → ∀ θ ∈ peakI r, 1/8 ≤ q r θ ∧ q r θ ≤ 1

variable {q : Kernel} {L : ℝ → ℝ} {r : ℝ}

lemma PeakProbe.background (h : PeakProbe q L) (d : ℕ) :
    RayCmp (fun r => baseInt d (q r)) L := by
  have hi (r : ℝ) (hr : 1 ≤ r) :
      IntegrableOn (fun θ : ℝ => sin θ^(d-2) * q r θ) front :=
    (((continuous_sin.pow _).mul (h.cont r hr)).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hp (r : ℝ) (hr : 1 ≤ r) : ∀ θ ∈ front, 0 ≤ sin θ^(d-2) * q r θ :=
    fun _ ht => mul_nonneg (pow_nonneg (Real.sin_pos_of_mem_Ioo (front_sub ht)).le _) (h.nn r hr _ ht)
  constructor
  · obtain ⟨C,hC,hq⟩ := h.above
    refine ⟨π/2*C,by positivity,?_⟩
    intro r hr
    apply le_trans (setIntegral_mono_on (hi r hr)
      ((show Continuous (fun _ : ℝ => C * L r) from continuous_const).integrableOn_Icc.mono_set
        Ioc_subset_Icc_self) front_meas ?_)
    · rw [setIntegral_const,front,smul_eq_mul,Real.volume_real_Ioc_of_le (by positivity),sub_zero,mul_assoc]
    intro θ ht
    have hs := (Real.sin_pos_of_mem_Ioo (front_sub ht)).le
    exact (mul_le_of_le_one_left (h.nn r hr θ ht)
      (pow_le_one₀ hs (Real.sin_le_one θ))).trans (hq r hr θ ht)
  have hd := mid_pos d
  refine ⟨18/midFactor d,by positivity,?_⟩
  intro r hr
  have hl : (∫ _θ in midFront, midFactor d * L r / 9) ≤ baseInt d (q r) := by
    apply le_trans _ (setIntegral_mono_set (hi r hr)
      ((ae_restrict_mem front_meas).mono (hp r hr)) (Eventually.of_forall mid_front))
    apply setIntegral_mono_on
      (continuous_const.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      ((hi r hr).mono_set mid_front) mid_meas
    intro θ ht
    have hs := Real.sin_pos_of_pos_of_lt_pi (by norm_num : (0:ℝ) < 1/2)
      (by linarith [front_interval])
    have hx : midFactor d ≤ sin θ^(d-2) :=
      pow_le_pow_left₀ hs.le (sector_sin (by norm_num) mid_sector θ ht) (d-2)
    linarith [mul_le_mul_of_nonneg_right hx (h.nn r hr θ (mid_front ht)),
      mul_le_mul_of_nonneg_left (h.mid r hr θ ht) hd.le]
  rw [setIntegral_const,midFront,smul_eq_mul,Real.volume_real_Ioc_of_le (by norm_num)] at hl
  rw [div_mul_eq_mul_div,le_div_iff₀ hd]
  linarith
end P23081.V3

