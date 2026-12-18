import Equator
open MeasureTheory Real Set Filter
namespace P23081

theorem impactFold (u : R3) {F : R3 → ENNReal} (hm : Measurable F)
    (he : ∀ y, F (-y) = F y) :
    (∫⁻ ω, impactKernel u F ω ∂surface) =
    ∫⁻ a, ENNReal.ofReal (‖u‖*(sin a.1/2))*F (outgoing u a.1 a.2) ∂angles := by
  rw [impactAngular u hm]
  by_cases hu : u = 0
  · simp [hu]
  have hc := capEven hu (F := fun y => F (‖u‖ • y)) (by fun_prop)
    (fun y => by simp only [smul_neg,he])
  have hk : ENNReal.ofReal (‖u‖/4)*2 = ENNReal.ofReal (‖u‖/2) := by
    rw [show ‖u‖/2 = ‖u‖/4*2 by ring,ENNReal.ofReal_mul (by positivity : 0 ≤ ‖u‖/4)]
    norm_num
  rw [hc,← mul_assoc,hk,← foldedAngle hu hm,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro a
  rw [← mul_assoc,← ENNReal.ofReal_mul (by positivity : 0 ≤ ‖u‖/2),
    show ‖u‖/2*sin a.1 = ‖u‖*(sin a.1/2) by ring]

noncomputable def impactTest (u : R3) (f : R3 → ℝ) (ω : R3) :=
  max (inner ℝ u ω) 0 * f (impactOut u ω)
noncomputable def angleTest (u : R3) (f : R3 → ℝ) (a : ℝ × ℝ) :=
  ‖u‖*(sin a.1/2)*f (outgoing u a.1 a.2)

theorem outgoingMeas (u : R3) : Measurable (fun a : ℝ × ℝ => outgoing u a.1 a.2) :=
  (impactFrame u).continuous.measurable.comp (measurable_const.smul sphere_cont.measurable)

theorem foldRealPart (u : R3) {f : R3 → ℝ} (hm : Measurable f) (he : ∀ y, f (-y) = f y) :
    (∫⁻ ω, ENNReal.ofReal (impactTest u f ω) ∂surface) =
    ∫⁻ a, ENNReal.ofReal (angleTest u f a) ∂angles := by
  have hh := impactFold u hm.ennreal_ofReal (fun y => by rw [he])
  refine Eq.trans ?_ (hh.trans ?_)
  · apply lintegral_congr
    intro ω
    rw [impactTest,ENNReal.ofReal_mul (le_max_right _ _),impactKernel]
    rcases le_total 0 (inner ℝ u ω) with h|h
    · rw [max_eq_left h]
    · rw [max_eq_right h,ENNReal.ofReal_zero,ENNReal.ofReal_eq_zero.mpr h]
  apply lintegral_congr_ae
  filter_upwards [angleSinNonneg] with a ha
  rw [angleTest,ENNReal.ofReal_mul (mul_nonneg (norm_nonneg _) (div_nonneg ha (by norm_num)))]

theorem impactIntegrable (u : R3) {f : R3 → ℝ} (hm : Measurable f) (he : ∀ y, f (-y) = f y) :
    Integrable (impactTest u f) surface ↔ Integrable (angleTest u f) angles := by
  have hi : Measurable (impactTest u f) := by unfold impactTest impactOut; fun_prop
  have hj : Measurable (angleTest u f) := by
    have h := outgoingMeas u
    exact (show Measurable (fun a : ℝ × ℝ => ‖u‖*(sin a.1/2)) by fun_prop).mul (hm.comp h)
  have hh := foldRealPart u hm.abs (fun y => by simp only [he])
  have hx (ω) : ‖impactTest u f ω‖ = impactTest u (fun y => |f y|) ω := by
    rw [Real.norm_eq_abs,impactTest,abs_mul,abs_of_nonneg (le_max_right _ _)]
    rfl
  have hy : (fun a => ENNReal.ofReal ‖angleTest u f a‖) =ᵐ[angles]
      fun a => ENNReal.ofReal (angleTest u (fun y => |f y|) a) := by
    filter_upwards [angleSinNonneg] with a ha
    rw [Real.norm_eq_abs,angleTest,abs_mul,
      abs_of_nonneg (mul_nonneg (norm_nonneg _) (div_nonneg ha (by norm_num)))]
    rfl
  simp only [Integrable,hi.aestronglyMeasurable,hj.aestronglyMeasurable,true_and,
    hasFiniteIntegral_iff_norm,hx]
  rw [hh,lintegral_congr_ae hy]

theorem impactIntegral (u : R3) {f : R3 → ℝ} (hm : Measurable f) (he : ∀ y, f (-y) = f y) :
    (∫ ω, impactTest u f ω ∂surface) = ∫ a, angleTest u f a ∂angles := by
  by_cases h : Integrable (angleTest u f) angles
  swap
  · rw [integral_undef h,integral_undef (mt (impactIntegrable u hm he).mp h)]
  have hn := foldRealPart u hm.neg (fun y => by simp only [he])
  have hi : impactTest u (fun y => -f y) = fun ω => -impactTest u f ω := by
    funext ω; simp [impactTest]
  have hj : angleTest u (fun y => -f y) = fun a => -angleTest u f a := by
    funext a; simp [angleTest]
  rw [hi,hj] at hn
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part,
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part h,foldRealPart u hm he,hn]
  exact (impactIntegrable u hm he).mpr h
end P23081
