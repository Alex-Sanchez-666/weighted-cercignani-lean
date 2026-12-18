import CloudWindow
open MeasureTheory Real Set Filter
namespace P23081
noncomputable def gasFloor := 1/2*cloudConst*exp (-(lossCoeff+4*lossCoeff^2))
theorem gasFloorPos : 0 < gasFloor := mul_pos (mul_pos (by norm_num) cloudConstPos) (exp_pos _)

variable {T e A B t : ℝ} {h : R3 → ℝ} {f : GasField}
theorem CloudWindow.floor (hw : CloudWindow h T e A B f) (ht : t ∈ Icc 0 T)
    (x v : R3) : gasFloor * exp (-(9/16)*cloudY t x v) ≤ f t x v := by
  refine le_trans ?_ (hw.lower t ht x v)
  rw [gasFloor,cloudFormula,← mul_assoc (1/2 : ℝ) cloudConst, mul_assoc,mul_assoc (1/2*cloudConst),
    ← exp_add,← exp_add]
  apply mul_le_mul_of_nonneg_left _ (mul_pos (by norm_num) cloudConstPos).le
  apply exp_le_exp.mpr
  have hc := mul_le_mul_of_nonneg_left (show t ≤ 1 by linarith [ht.2,hw.time.small])
    (mul_nonneg lossCoeffNonneg (speed_pos v).le)
  unfold speed at hc ⊢
  unfold cloudY
  linarith [sq_nonneg (‖v‖-8*lossCoeff),sq_nonneg ‖x-t • v‖]

noncomputable def pairY (t : ℝ) (x v w : R3) := cloudY t x v + cloudY t x w

theorem CloudWindow.pairFloor (hw : CloudWindow h T e A B f) (ht : t ∈ Icc 0 T)
    (x v w : R3) : gasFloor^2 * exp (-(9/16)*pairY t x v w) ≤ f t x v*f t x w := by
  rw [pairY,mul_add,exp_add,sq,mul_mul_mul_comm]
  exact mul_le_mul (hw.floor ht x v) (hw.floor ht x w) (mul_pos gasFloorPos (exp_pos _)).le
    (hw.mild.nonneg t ht x v)

theorem CloudWindow.pairDeviation (hw : CloudWindow h T e A B f) (ht : t ∈ Icc 0 T)
    (x v w : R3) :
    |f t x v*f t x w-freeCloud t x v*freeCloud t x w| ≤
      2*gasRadius*(A*e)*exp (-(5/16)*pairY t x v w) := by
  have hi (y : R3) := hw.close t ht x y
  simp only [Pi.sub_apply] at hi
  have hx := hw.mild.control.bound t ht x w
  have hy := freeControl.bound t ht x v
  have h1 := mul_le_mul (hi v) hx (abs_nonneg _) ((abs_nonneg _).trans (hi v))
  have h2 := mul_le_mul hy (hi w) (abs_nonneg _) ((abs_nonneg _).trans hy)
  rw [show f t x v*f t x w-freeCloud t x v*freeCloud t x w =
    (f t x v-freeCloud t x v)*f t x w+freeCloud t x v*(f t x w-freeCloud t x w) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  refine (add_le_add h1 h2).trans ?_
  have hp : 0 ≤ A*e := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hi v)) (exp_pos _)
  have hq : 0 ≤ pairY t x v w := add_nonneg (cloudYNonneg _ _ _) (cloudYNonneg _ _ _)
  have hr : envelopeY t x v*envelopeY t x w ≤ exp (-(5/16)*pairY t x v w) := by
    rw [envelopeY,envelopeY,← exp_add,← mul_add]
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (neg_le_neg (decayLower (ht.2.trans hw.time.small))) hq)
  have := gasRadiusPos
  linarith [mul_le_mul_of_nonneg_left hr (show 0 ≤ 2*gasRadius*(A*e) by positivity)]
end P23081
