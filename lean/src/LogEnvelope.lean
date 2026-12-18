import Virial
import CloudTheorem
open MeasureTheory Real Set Filter
namespace P23081
noncomputable def gasWeight (t : ℝ) (z : GasState) := 1+cloudY t z.1 z.2
noncomputable def gasLogConst := 1+|log gasFloor|+|log gasRadius|
noncomputable def tailConst := 16*exp (1/8)*gasRadius
noncomputable def gasSection (f : GasField) (t : ℝ) (z : GasState) := f t z.1 z.2

theorem weightOne (t : ℝ) (z : GasState) : 1 ≤ gasWeight t z :=
  le_add_of_nonneg_right (cloudYNonneg _ _ _)
theorem gasLogConstPos : 0 < gasLogConst := by unfold gasLogConst; positivity
theorem tailConstPos : 0 < tailConst := by have := gasRadiusPos; unfold tailConst; positivity
theorem weightMeas (t : ℝ) : Measurable (gasWeight t) := by unfold gasWeight cloudY; fun_prop

variable {T e A B t : ℝ} {h : R3 → ℝ} {f : GasField}
theorem CloudWindow.logBound (hw : CloudWindow h T e A B f) (ht : t ∈ Icc 0 T)
    (z : GasState) : |log (gasSection f t z)| ≤ gasLogConst*gasWeight t z := by
  have hp := hw.mild.strictPos hw.time hw.small ht z.1 z.2
  have hl := log_le_log (mul_pos gasFloorPos (exp_pos _)) (hw.floor ht z.1 z.2)
  rw [log_mul gasFloorPos.ne' (exp_pos _).ne',log_exp] at hl
  have hu := log_le_log hp (hw.pointBound ht z.1 z.2)
  have hy := cloudYNonneg t z.1 z.2
  unfold gasSection gasLogConst gasWeight
  rw [abs_le]
  constructor <;> linarith [abs_nonneg (log gasFloor),abs_nonneg (log gasRadius),
    neg_le_abs (log gasFloor),le_abs_self (log gasRadius),
    mul_nonneg (abs_nonneg (log gasFloor)) hy,mul_nonneg (abs_nonneg (log gasRadius)) hy]

theorem CloudWindow.tailPoint (hw : CloudWindow h T e A B f) (ht : t ∈ Icc 0 T)
    (z : GasState) :
    exp (gasWeight t z/16)*gasWeight t z*gasSection f t z ≤ tailConst*gasMajor t z := by
  let W := gasWeight t z
  let Y := cloudY t z.1 z.2
  have hy : 0 ≤ Y := cloudYNonneg _ _ _
  have hw1 : 1 ≤ W := weightOne t z
  have hv : W ≤ 16*exp (W/16) := by linarith [add_one_le_exp (W/16)]
  have hf : gasSection f t z ≤ gasRadius*exp (-decay t*Y) :=
    (le_abs_self _).trans (hw.mild.control.bound t ht z.1 z.2)
  have ha := mul_le_mul (mul_le_mul_of_nonneg_left hv (exp_pos (W/16)).le) hf
    (hw.mild.nonneg t ht z.1 z.2) (by positivity)
  refine ha.trans ?_
  have he : exp (W/16)*exp (W/16)*exp (-decay t*Y) ≤ exp (1/8)*exp (-(1/8)*Y) := by
    rw [← exp_add,← exp_add,← exp_add]
    apply exp_le_exp.mpr
    have hq : W = 1+Y := rfl
    linarith [mul_le_mul_of_nonneg_right (decayLower (ht.2.trans hw.time.small)) hy]
  have hs : 1 ≤ speed z.2 ^ 2 := by nlinarith [speed_one z.2]
  have hh := mul_le_mul he hs zero_le_one (mul_pos (exp_pos _) (exp_pos _)).le
  have hi := mul_le_mul_of_nonneg_left hh (show 0 ≤ 16*gasRadius from
    mul_nonneg (by norm_num) gasRadiusPos.le)
  unfold tailConst gasMajor
  unfold Y at *
  linarith

theorem CloudWindow.weightPoint (hw : CloudWindow h T e A B f) (ht : t ∈ Icc 0 T)
    (z : GasState) : gasWeight t z*gasSection f t z ≤ tailConst*gasMajor t z := by
  have hp : 0 ≤ gasWeight t z := zero_le_one.trans (weightOne _ _)
  refine le_trans ?_ (hw.tailPoint ht z)
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hp
    (one_le_exp_iff.mpr (by positivity))) (hw.mild.nonneg t ht z.1 z.2)

theorem CloudWindow.weightInt (hw : CloudWindow h T e A B f) (ht : t ∈ Icc 0 T) :
    Integrable (fun z => gasWeight t z*gasSection f t z) := by
  have hm := (weightMeas t).mul (hw.mild.sectionMeas t)
  refine ((gasMajorIntegral t).1.const_mul tailConst).mono' hm.aestronglyMeasurable ?_
  filter_upwards with z
  rw [Real.norm_eq_abs,gasSection,abs_of_nonneg (mul_nonneg (zero_le_one.trans (weightOne t z))
    (hw.mild.nonneg t ht z.1 z.2))]
  exact hw.weightPoint ht z
end P23081
