import GasCollision
open MeasureTheory Real Set Filter
namespace P23081

theorem gasSpeedBound (v w : R3) : ‖v-w‖ ≤ speed v * speed w := by
  unfold speed
  nlinarith [norm_sub_le v w,mul_nonneg (norm_nonneg v) (norm_nonneg w)]

variable {T A B t : ℝ} {g l : GasField}

theorem gasTermBound (ha : 0 ≤ A) (hb : 0 ≤ B) (hg : GasBound g T A) (hl : GasBound l T B)
    (hT : T ≤ 1/16) (ht : t ∈ Icc 0 T) (x v w : R3) (a : ℝ × ℝ) :
    |gasTerm (g t x) (l t x) v w a| ≤
    A * B * speed v * envelopeY t x v * gasPartner w := by
  have hx (y z : R3) : |g t x y * l t x z| ≤ A*B*(envelopeY t x y*envelopeY t x z) := by
    rw [abs_mul,mul_mul_mul_comm A]
    exact mul_le_mul (hg t ht x y) (hl t ht x z) (abs_nonneg _)
      (mul_nonneg ha (exp_pos _).le)
  have hi := hx (v+gasJump v w a) (w-gasJump v w a)
  rw [pairEnvelope] at hi
  have hj := (abs_sub (g t x (v+gasJump v w a)*l t x (w-gasJump v w a))
    (g t x v*l t x w)).trans (add_le_add hi (hx v w))
  have hk := partnerDecay (ht.2.trans hT) x w
  have hm := mul_le_mul_of_nonneg_left hk (show 0 ≤ A*B*envelopeY t x v from
    mul_nonneg (mul_nonneg ha hb) (exp_pos _).le)
  rw [gasTerm,abs_mul,abs_mul,abs_of_nonneg (norm_nonneg _),abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have hv := mul_le_mul (gasSpeedBound v w)
    (div_le_div_of_nonneg_right (abs_sin_le_one a.1) (by norm_num : (0:ℝ) ≤ 2))
    (by positivity) (mul_pos (speed_pos v) (speed_pos w)).le
  have hn : 0 ≤ speed v * speed w * (1/2) := by have := speed_pos v; have := speed_pos w; positivity
  refine (mul_le_mul hv hj (abs_nonneg _) hn).trans ?_
  unfold gasPartner
  linarith [mul_le_mul_of_nonneg_left hm (mul_pos (speed_pos v) (speed_pos w)).le]

noncomputable def gasConstant := angles.real univ * ∫ w, gasPartner w

theorem gasConstantNonneg : 0 ≤ gasConstant := mul_nonneg measureReal_nonneg
  (integral_nonneg fun w => mul_nonneg (speed_pos w).le (exp_pos _).le)

theorem gasQBound (ha : 0 ≤ A) (hb : 0 ≤ B) (hg : GasBound g T A) (hl : GasBound l T B)
    (hT : T ≤ 1/16) (ht : t ∈ Icc 0 T) (x v : R3) :
    |gasQ (g t x) (l t x) v| ≤ gasConstant * A * B * speed v * envelopeY t x v := by
  let R := A*B*speed v*envelopeY t x v
  rw [← Real.norm_eq_abs,gasQ]
  refine (norm_integral_le_of_norm_le (gasPartnerInt.const_mul (angles.real univ * R)) ?_).trans_eq ?_
  · filter_upwards with w
    have h := norm_integral_le_of_norm_le (integrable_const (μ := angles) (R * gasPartner w))
      (f := gasTerm (g t x) (l t x) v w) (Eventually.of_forall fun a => by
        rw [Real.norm_eq_abs]; exact gasTermBound ha hb hg hl hT ht x v w a)
    rw [integral_const,smul_eq_mul,← mul_assoc] at h
    exact h
  rw [integral_const_mul]
  unfold R gasConstant
  ring
end P23081
