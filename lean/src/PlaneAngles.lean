import CartesianVolume
open MeasureTheory Real Set Filter
namespace P23081

theorem planeAngle {F : ℝ × ℝ → ENNReal} (hm : Measurable F) :
    (∫⁻ p, F p) = ∫⁻ r : ℝ, ENNReal.ofReal r *
      ∫⁻ a in Ioc 0 (2*π), F (r*cos a,r*sin a) := by
  rw [← lintegral_neg_eq_self F,flatPolar (F := fun p => F (-p)) (hm.comp measurable_neg)]
  have he (r : ℝ) : (∫⁻ a in Ioo (-π) π, ENNReal.ofReal r * F (-(r*cos a,r*sin a))) =
      ENNReal.ofReal r * ∫⁻ a in Ioc 0 (2*π), F (r*cos a,r*sin a) := by
    rw [← azimuthShift (F := fun a => F (r*cos a,r*sin a)) (by fun_prop),
      ← lintegral_const_mul _ (by fun_prop)]
    simp only [cos_add,sin_add,cos_pi,sin_pi,neg_one_mul,zero_mul,sub_zero,zero_add,mul_neg]
    rfl
  simp_rw [he]
  symm
  rw [← lintegral_indicator measurableSet_Ioi]
  apply lintegral_congr
  intro r
  by_cases h : 0 < r
  · rw [indicator_of_mem (mem_Ioi.mpr h)]
  rw [indicator_of_notMem (show r ∉ Ioi (0:ℝ) from h),ENNReal.ofReal_eq_zero.mpr (le_of_not_gt h),zero_mul]

theorem halfPlaneAngle {F : ℝ × ℝ → ENNReal} (hm : Measurable F) :
    (∫⁻ p : ℝ × ℝ, ENNReal.ofReal p.2*F p) =
      ∫⁻ r in Ioi (0:ℝ), ∫⁻ a in Ioc 0 π,
        ENNReal.ofReal (r^2)*ENNReal.ofReal (sin a)*F (r*cos a,r*sin a) := by
  rw [flatPolar (measurable_snd.ennreal_ofReal.mul hm)]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have hp : 0 < r := hr
  have he : Ioo (0:ℝ) π ⊆ Ioo (-π) π := Ioo_subset_Ioo_left (neg_nonpos.mpr pi_pos.le)
  rw [← Measure.restrict_congr_set (Ioo_ae_eq_Ioc (a := (0:ℝ)) (b := π)),
    ← lintegral_indicator measurableSet_Ioo,← lintegral_indicator measurableSet_Ioo]
  apply lintegral_congr
  intro a
  by_cases ha : a ∈ Ioo (0:ℝ) π
  · rw [indicator_of_mem ha,indicator_of_mem (he ha),ENNReal.ofReal_mul hp.le,sq,
      ENNReal.ofReal_mul hp.le]
    ac_rfl
  rw [indicator_of_notMem ha]
  by_cases hb : a ∈ Ioo (-π) π
  · have ht : a ≤ 0 := le_of_not_gt fun h => ha ⟨h,hb.2⟩
    have hz := sin_nonpos_of_nonpos_of_neg_pi_le ht hb.1.le
    rw [indicator_of_mem hb,ENNReal.ofReal_eq_zero.mpr (mul_nonpos_of_nonneg_of_nonpos hp.le hz),
      zero_mul,mul_zero]
  rw [indicator_of_notMem hb]
end P23081
