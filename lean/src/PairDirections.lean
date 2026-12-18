import RelativeCoordinates
open MeasureTheory Real Set Filter
namespace P23081
variable {F : PairState → ENNReal}

theorem angularTestCap (hm : Measurable F) (c : R3) {u : R3} (hu : u ≠ 0) :
    angularTest F (splitPair c u) = ENNReal.ofReal (‖u‖/2) *
      ∫⁻ y in forwardCap u, F (endpoints c u (‖u‖ • y)) ∂surface := by
  have he : Measurable (fun v => F (endpoints c u v)) := by unfold endpoints splitPair; fun_prop
  rw [← foldedAngle hu he,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro a
  rw [splitCollision,hardWeight]
  simp only [splitDiff]
  rw [show ‖u‖*(sin a.1/2) = ‖u‖/2*sin a.1 by ring,
    ENNReal.ofReal_mul (by positivity : 0 ≤ ‖u‖/2),mul_assoc]

noncomputable def directionTest (F : PairState → ENNReal) (c : R3) (r : ℝ) (x y : R3) :=
  (forwardCap x).indicator (fun z => F (endpoints c (r • x) (r • z))) y

theorem directionMeas (hm : Measurable F) (c : R3) (r : ℝ) :
    Measurable (Function.uncurry (directionTest F c r)) := by
  let E := {p : R3 × R3 | 0 ≤ inner ℝ p.1 p.2}
  have hs : MeasurableSet E := (isClosed_le continuous_const
    (show Continuous (fun p : R3 × R3 => inner ℝ p.1 p.2) by fun_prop)).measurableSet
  have he : Function.uncurry (directionTest F c r) =
      E.indicator (fun p => F (endpoints c (r • p.1) (r • p.2))) := by
    funext p
    simp only [Function.uncurry,directionTest,indicator,forwardCap,E,mem_setOf_eq]
  rw [he]
  apply Measurable.indicator _ hs
  unfold endpoints splitPair
  fun_prop

noncomputable def directions (F : PairState → ENNReal) (c : R3) (r : ℝ) :=
  ∫⁻ x, ∫⁻ y, directionTest F c r x y ∂surface ∂surface

theorem radialTest (hm : Measurable F) (c : R3) {r : ℝ} (hr : 0 < r) :
    (∫⁻ x, angularTest F (splitPair c (r • x)) ∂surface) =
      ENNReal.ofReal (r/2)*directions F c r := by
  unfold directions
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr_ae
  filter_upwards [surfaceUnit] with x hx
  have he : ‖r • x‖ = r := by rw [norm_smul,hx,mul_one,Real.norm_of_nonneg hr.le]
  have hu : r • x ≠ 0 := norm_pos_iff.mp (he.symm ▸ hr)
  have hs : forwardCap (r • x) = forwardCap x := by
    ext y
    simp only [forwardCap,mem_setOf_eq,real_inner_smul_left,mul_nonneg_iff_of_pos_left hr]
  rw [angularTestCap hm c hu,he,hs]
  unfold directionTest
  rw [lintegral_indicator (forwardMeas x)]

theorem pairDirections (hm : Measurable F) :
    (∫⁻ p, F p ∂pairLaw) = ∫⁻ c, ∫⁻ r in Ioi (0:ℝ),
      ENNReal.ofReal (r^2)*(ENNReal.ofReal (r/2)*directions F c r) := by
  rw [pairRelative hm]
  apply lintegral_congr
  intro c
  have ha := angularTestMeas hm
  rw [sphereRadial (F := fun u => angularTest F (splitPair c u)) (by unfold splitPair; fun_prop)]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  rw [radialTest hm c hr]
end P23081
