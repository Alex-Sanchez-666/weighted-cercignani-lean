import ImpactCoordinates
open MeasureTheory Real Set Filter
namespace P23081

noncomputable def impactKernel (u : R3) (F : R3 → ENNReal) (ω : R3) :=
  ENNReal.ofReal (inner ℝ u ω) * F (impactOut u ω)

theorem impactMeas (u : R3) {F : R3 → ENNReal} (hm : Measurable F) :
    Measurable (impactKernel u F) := by unfold impactKernel impactOut; fun_prop

theorem impactCap (u : R3) {F : R3 → ENNReal} (hm : Measurable F) :
    (∫⁻ ω, impactKernel u F ω ∂surface) =
    ∫⁻ a in Ioc 0 (π/2), ∫⁻ b in Ioc 0 (2*π),
      ENNReal.ofReal (sin a)*impactKernel u F (impactFrame u (sphereDir a b)) := by
  let G := fun ω => impactKernel u F (impactFrame u ω)
  have hg : Measurable G := (impactMeas u hm).comp (impactFrame u).continuous.measurable
  rw [← surfaceIso (impactFrame u) (impactMeas u hm)]
  apply capIntegral (F := G) hg
  intro a ha b
  split
  · rfl
  · next hh =>
    have he : inner ℝ u (impactFrame u (sphereDir a b)) = ‖u‖*cos a := frameDot _ _ _
    have hc := cos_nonpos_of_pi_div_two_le_of_le (le_of_not_ge hh) (by linarith [ha.2,pi_pos])
    unfold G impactKernel
    rw [he,ENNReal.ofReal_eq_zero.mpr (mul_nonpos_of_nonneg_of_nonpos (norm_nonneg u) hc),zero_mul]

theorem impactAngular (u : R3) {F : R3 → ENNReal} (hm : Measurable F) :
    (∫⁻ ω, impactKernel u F ω ∂surface) =
      ENNReal.ofReal (‖u‖/4) * ∫⁻ σ, F (‖u‖ • σ) ∂surface := by
  let H := fun σ => F (impactFrame u (‖u‖ • (-σ)))
  have hL := (impactFrame u).continuous.measurable
  have hh : Measurable H := by unfold H; fun_prop
  have hs : (∫⁻ σ, H σ ∂surface) = ∫⁻ σ, F (‖u‖ • σ) ∂surface := by
    rw [← surfaceIso (impactFrame u) (F := fun σ => F (‖u‖ • σ)) (by fun_prop)]
    unfold H
    simp only [map_smul]
    exact surfaceNeg (H := fun σ => F (‖u‖ • impactFrame u σ)) (by fun_prop)
  let k := fun a => ∫⁻ b in Ioc 0 (2*π), ENNReal.ofReal (sin a)*H (sphereDir a b)
  have hk : Measurable k :=
    Measurable.lintegral_prod_right (measurable_fst.sin.ennreal_ofReal.mul (hh.comp sphere_cont.measurable))
  have he : (∫⁻ ω, impactKernel u F ω ∂surface) =
      ENNReal.ofReal (‖u‖/2) * ∫⁻ a in Ioc 0 (π/2), k (2*a) := by
    rw [impactCap u hm,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with a ha
    unfold k
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_congr
    intro b
    have hd : inner ℝ u (impactFrame u (sphereDir a b)) = ‖u‖*cos a := frameDot _ _ _
    rw [impactKernel,hd,impactDirection,← mul_assoc,impactFactor ha, mul_assoc]
  rw [he,doubleAngleIntegral hk,← mul_assoc,← ENNReal.ofReal_mul (by positivity : 0 ≤ ‖u‖/2),
    show ‖u‖/2*(1/2) = ‖u‖/4 by ring,← hs,surfaceFormula hh]
end P23081
