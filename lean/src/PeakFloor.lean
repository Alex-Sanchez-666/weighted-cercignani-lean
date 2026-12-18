import PeakIntegral
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}
variable {r : ℝ}

theorem peak_angular (hd : 2 ≤ d) (hr : 0 < r) : Angular d (peakB d r) := by
  have hm : Measurable (peakB d r) :=
    (peakB_meas d).comp (measurable_const.prodMk measurable_id)
  have hn : ∀ θ ∈ front, 0 ≤ peakB d r θ := fun _ ht => zero_le_one.trans (peakB_base d hr ht)
  have hi := (peak_split d r (show Continuous (fun θ : ℝ => θ^2) by fun_prop)).1
  refine ⟨hd,hm,hn,(polar_int_iff d hm hn _).mpr hi,?_⟩
  rw [polar_int_eq d hm hn]
  have hs : ∀ᵐ x ∂volume.restrict front, 0 ≤ polarWeight d (peakB d r) x * x^2 :=
    (ae_restrict_mem front_meas).mono fun _ ht => mul_nonneg (weight_pos hn d ht) (sq_nonneg _)
  rw [integral_pos_iff_support_of_nonneg_ae hs hi]
  have hh : 0 < volume.restrict front midFront := by
    rw [Measure.restrict_apply mid_meas,inter_eq_left.mpr mid_front]; exact mid_area
  apply hh.trans_le
  apply measure_mono
  intro x hx
  have ht := mid_front hx
  exact (mul_pos (mul_pos (zero_lt_one.trans_le (peakB_base d hr ht))
    (pow_pos (Real.sin_pos_of_mem_Ioo (front_sub ht)) _)) (sq_pos_of_pos ht.1)).ne'

lemma peak_cont_int (r : ℝ) {F : ℝ → ℝ} (hF : Continuous F) :
    IntegrableOn F (peakI r) :=
  hF.integrableOn_Icc.mono_set ((peak_inside r).trans Ioc_subset_Icc_self)

lemma peak_second (d : ℕ) (hr : 0 < r) :
    peakAdd d r * (∫ θ in peakI r, θ^2) ≤ peakEnv d r / 2 := by
  have hp := (peak_bounds d hr).1
  by_cases hs : 1 ≤ r
  · have ha : 0 ≤ peakAdd d r := by unfold peakAdd; positivity
    apply le_trans (mul_le_mul_of_nonneg_left
      (setIntegral_mono_on (peak_cont_int r (show Continuous (fun x : ℝ => x^2) by fun_prop))
        (peak_cont_int r (show Continuous (fun _ : ℝ => (1/r)^2) from continuous_const)) (peakI_meas r)
        (fun θ ht => pow_le_pow_left₀ ((peak_inside r) ht).1.le
          (show θ ∈ Ioo ((1/2)/r) (1/r) by rwa [← peakI_eq hs]).2.le 2)) ha)
    rw [peak_const hs,peakAdd]
    exact le_of_eq (by field_simp)
  have he : peakI r = ∅ := eq_empty_of_forall_notMem fun _ h => hs h.1
  rw [he,setIntegral_empty,mul_zero]; positivity

theorem peak_floor (hd : 2 ≤ d) : AngularFloor d (peakB d) := by
  refine ⟨⟨peakB_meas d,fun _ hr => peak_angular hd hr⟩,?_,midFront,1/2,midFactor d,
    by norm_num,mid_pos d,mid_meas,mid_area,mid_sector,?_⟩
  · have h (r : ℝ) (hr : 0 < r) : (∫ θ, θ^2 ∂beta d (peakB d r)) ≤
        baseInt d (fun x => x^2) + 1/2 := by
      have ha := peak_angular hd hr
      rw [polar_int_eq d ha.meas ha.nonneg,
        (peak_split d r (show Continuous (fun x : ℝ => x^2) by fun_prop)).2]
      linarith [peak_second d hr,(peak_bounds d hr).2]
    exact ⟨_,(peak_angular hd zero_lt_one).nonzero.trans_le (h _ zero_lt_one),h⟩
  intro r hr θ ht
  have hs := Real.sin_pos_of_pos_of_lt_pi (by norm_num : (0:ℝ) < 1/2)
    (by linarith [front_interval])
  have hi := pow_le_pow_left₀ hs.le (sector_sin (by norm_num) mid_sector θ ht) (d-2)
  exact hi.trans (le_mul_of_one_le_left ((mid_pos d).le.trans hi) (peakB_base d hr (mid_front ht)))
end P23081.V3

