import CloudNorm
open MeasureTheory Real Set Filter
namespace P23081
variable {T e t : ℝ} {h : R3 → ℝ} {f : GasField}

theorem GasMild.termLower (hf : GasMild h e T f) (hT : GasTime T) (ht : t ∈ Icc 0 T)
    (x v w : R3) (a : ℝ × ℝ) (ha : 0 ≤ sin a.1) :
    -(gasRadius*speed v*f t x v)*gasPartner w ≤ gasTerm (f t x) (f t x) v w a := by
  have hg := hf.nonneg t ht x
  have hw := (le_abs_self _).trans (hf.control.bound t ht x w)
  have hi := hw.trans (mul_le_mul_of_nonneg_left (partnerDecay (ht.2.trans hT.small) x w)
    gasRadiusPos.le)
  have hk : ‖v-w‖ * (sin a.1/2) ≤ speed v*speed w :=
    (mul_le_of_le_one_right (norm_nonneg _) (by linarith [sin_le_one a.1])).trans (gasSpeedBound v w)
  have hj := mul_le_mul hk (mul_le_mul_of_nonneg_left hi (hg v))
    (mul_nonneg (hg v) (hg w)) (mul_pos (speed_pos v) (speed_pos w)).le
  have hn := mul_nonneg (mul_nonneg (norm_nonneg (v-w)) (div_nonneg ha (by norm_num : (0:ℝ)≤2)))
    (mul_nonneg (hg (v+gasJump v w a)) (hg (w-gasJump v w a)))
  unfold gasTerm gasPartner
  linarith

noncomputable def lossCoeff := gasConstant*gasRadius
theorem lossCoeffNonneg : 0 ≤ lossCoeff := mul_nonneg gasConstantNonneg gasRadiusPos.le

theorem GasMild.qLower (hf : GasMild h e T f) (hT : GasTime T) (ht : t ∈ Icc 0 T)
    (x v : R3) : -(lossCoeff*speed v)*f t x v ≤ gasQ (f t x) (f t x) v := by
  let C := -(gasRadius*speed v*f t x v)
  unfold gasQ
  refine le_trans ?_ (integral_mono (gasPartnerInt.const_mul (angles.real univ * C))
    (partnerInt hf.control hf.control hT.small ht x v) ?_)
  · rw [integral_const_mul]
    unfold C lossCoeff gasConstant
    exact le_of_eq (by ring)
  intro w
  have hu := integral_mono_ae (integrable_const (μ := angles) (C*gasPartner w))
    (gasAngleInt hf.control hf.control hT.small ht x v w)
    (angleSinNonneg.mono fun a ha => hf.termLower hT ht x v w a ha)
  rw [integral_const,smul_eq_mul,← mul_assoc] at hu
  exact hu
end P23081
