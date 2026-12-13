import IncomingSampling
import Equator
open MeasureTheory Real Set Filter
namespace P23081

theorem latitudeAvoid {u : R3} (hu : u ≠ 0) (c : ℝ) {a : ℝ} (ha : a ∈ Ioc 0 π)
    (hx : a ≠ arccos (c/‖u‖)) (b : ℝ) :
    inner ℝ u (impactFrame u (sphereDir a b)) ≠ c := by
  change inner ℝ u (reflectIso _ _) ≠ c
  rw [frameDot]
  intro he
  apply hx
  rw [← he,mul_div_cancel_left₀ _ (norm_ne_zero_iff.mpr hu),arccos_cos ha.1.le ha.2]
theorem latitudeNull {u : R3} (hu : u ≠ 0) (c : ℝ) : ∀ᵐ y ∂surface, inner ℝ u y ≠ c := by
  let E := {y : R3 | inner ℝ u y = c}
  have hm : MeasurableSet E := (isClosed_eq (show Continuous (fun y : R3 => inner ℝ u y)
    by fun_prop) continuous_const).measurableSet
  let H := E.indicator (fun _ => (1:ENNReal))
  have hh : Measurable H := measurable_const.indicator hm
  have he : (∫⁻ y, H y ∂surface) = 0 := by
    rw [← surfaceIso (impactFrame u) hh,surfaceFormula (F := fun y => H (impactFrame u y))
      (hh.comp (impactFrame u).continuous.measurable)]
    rw [← lintegral_zero (μ := volume.restrict (Ioc (0:ℝ) π))]
    apply lintegral_congr_ae
    have hne : ∀ᵐ a : ℝ, a ≠ arccos (c/‖u‖) := by simp [ae_iff]
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae hne] with a ha hx
    have hz (b : ℝ) : H (impactFrame u (sphereDir a b)) = 0 :=
      indicator_of_notMem (show impactFrame u (sphereDir a b) ∉ E from latitudeAvoid hu c ha hx b) _
    simp [hz]
  simp only [H,lintegral_indicator hm,lintegral_const,Measure.restrict_apply_univ,one_mul] at he
  simpa only [ae_iff,ne_eq,not_not] using he

theorem secondContactNull {d : ℝ} (hd : 0 < d) {a b : R3} (hab : d < ‖a-b‖) :
    ∀ᵐ n ∂surface, ‖a-d • n-b‖ ≠ d := by
  have hu := norm_pos_iff.mp (hd.trans hab)
  filter_upwards [surfaceUnit,latitudeNull hu (‖a-b‖^2/(2*d))] with n hn hh
  intro he
  rw [sub_right_comm] at he
  have hs := congrArg (fun r : ℝ => r^2) he
  dsimp only at hs
  rw [norm_sub_sq_real] at hs
  simp only [real_inner_smul_right,norm_smul,hn,mul_one,
    Real.norm_eq_abs,sq_abs] at hs
  apply hh
  apply (eq_div_iff (by positivity : 2*d ≠ 0)).mpr
  linarith
end P23081
