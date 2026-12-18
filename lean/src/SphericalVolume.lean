import PlaneAngles
open MeasureTheory Real Set Filter
namespace P23081

noncomputable def longitude (F : R3 → ENNReal) (p : ℝ × ℝ) :=
  ∫⁻ a in Ioc 0 (2*π), F (cart3 (p.1,p.2*cos a,p.2*sin a))

theorem longitudeMeas {F : R3 → ENNReal} (hm : Measurable F) : Measurable (longitude F) := by
  have hc := cart3Preserving.measurable
  unfold longitude
  apply Measurable.lintegral_prod_right
  fun_prop

theorem cylinderVolume {F : R3 → ENNReal} (hm : Measurable F) :
    (∫⁻ z, F z) = ∫⁻ p : ℝ × ℝ, ENNReal.ofReal p.2 * longitude F p := by
  rw [← cart3Preserving.lintegral_comp hm]
  have hc := cart3Preserving.measurable
  change (∫⁻ p, F (cart3 p) ∂(volume : Measure ℝ).prod volume) =
    ∫⁻ p, ENNReal.ofReal p.2 * longitude F p ∂(volume : Measure ℝ).prod volume
  rw [lintegral_prod _ (by fun_prop),lintegral_prod _ (measurable_snd.ennreal_ofReal.mul (longitudeMeas hm)).aemeasurable]
  apply lintegral_congr
  intro x
  exact planeAngle (F := fun p => F (cart3 (x,p))) (by fun_prop)

theorem spherePoint (r a b : ℝ) :
    cart3 (r*cos a,r*sin a*cos b,r*sin a*sin b) = r • sphereDir a b := by
  ext i
  fin_cases i <;> simp [cart3,sphereDir,mul_assoc]

theorem sphereVolume {F : R3 → ENNReal} (hm : Measurable F) :
    (∫⁻ z, F z) = ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (r^2) *
      ∫⁻ a in Ioc 0 π, ∫⁻ b in Ioc 0 (2*π), ENNReal.ofReal (sin a)*F (r • sphereDir a b) := by
  rw [cylinderVolume hm,halfPlaneAngle (longitudeMeas hm)]
  apply lintegral_congr
  intro r
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro a
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,← mul_assoc]
  simp only [longitude,spherePoint]
end P23081
