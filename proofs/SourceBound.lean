import TravelIntegral
open MeasureTheory Real Set Filter
namespace P23081
noncomputable def pathRate := gasConstant*gasRadius*gasRadius
noncomputable def entropyRate := (1+gasLogConst)*(16*exp (1/16))*pathRate

theorem pathRateNonneg : 0 ≤ pathRate := by
  have := gasConstantNonneg
  unfold pathRate
  exact mul_nonneg (mul_nonneg gasConstantNonneg gasRadiusPos.le) gasRadiusPos.le

theorem pathEnvelope {s t : ℝ} (hs : s ≤ 1/16) (z : GasState) :
    gasWeight s (travel t s z)*envelopeY s (back t s z.1 z.2) z.2 ≤
      16*exp (1/16)*exp (-(1/8)*cloudY t z.1 z.2) := by
  let Y := cloudY t z.1 z.2
  have hn : 0 ≤ Y := cloudYNonneg _ _ _
  change (1+cloudY s (back t s z.1 z.2) z.2)*_ ≤ _
  rw [envelopeY,(cloudTravel t s z.1 z.2).1]
  have hl : 1+Y ≤ 16*exp ((1+Y)/16) := by linarith [add_one_le_exp ((1+Y)/16)]
  refine (mul_le_mul_of_nonneg_right hl (exp_pos _).le).trans ?_
  rw [mul_assoc,mul_assoc,← exp_add,← exp_add]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply exp_le_exp.mpr
  change (1+Y)/16 + -decay s*Y ≤ 1/16 + -(1/8)*Y
  linarith [mul_le_mul_of_nonneg_right (decayLower hs) hn]

variable {h : R3 → ℝ} {T e A B t s : ℝ} {f : GasField}

theorem CloudWindow.qPath (hw : CloudWindow h T e A B f) (hs : s ∈ Icc 0 T) (t : ℝ) (z : GasState) :
    |qSection f s (travel t s z)| ≤ pathRate*gasMajor t z := by
  have hn := hw.mild.control
  have hh := gasQBound hn.pos hn.pos hn.bound hn.bound hw.time.small hs (back t s z.1 z.2) z.2
  have hv := speed_one z.2
  have he : speed z.2 ≤ speed z.2 ^ 2 := by nlinarith
  refine hh.trans ?_
  rw [gasMajor,← mul_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_left he pathRateNonneg)
    (envelopeWide (hs.2.trans hw.time.small) _ _) (exp_pos _).le (mul_nonneg pathRateNonneg (sq_nonneg _))

theorem CloudWindow.entropyPathBound (hw : CloudWindow h T e A B f) (hs : s ∈ Icc 0 T)
    (t : ℝ) (z : GasState) :
    |entropySource f s (travel t s z)| ≤ entropyRate*gasMajor t z := by
  let W := gasWeight s (travel t s z)
  have hx : 1 ≤ W := weightOne _ _
  have hp := gasLogConstPos
  have hv := speed_one z.2
  have he : speed z.2 ≤ speed z.2 ^ 2 := by nlinarith
  have hl : |1+log (gasSection f s (travel t s z))| ≤ (1+gasLogConst)*W := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_one,add_mul,one_mul]
    exact add_le_add hx (hw.logBound hs _)
  have hn := hw.mild.control
  have hh := gasQBound hn.pos hn.pos hn.bound hn.bound hw.time.small hs (back t s z.1 z.2) z.2
  rw [entropySource,abs_mul]
  refine (mul_le_mul hl hh (abs_nonneg _) (mul_nonneg (by positivity) (zero_le_one.trans hx))).trans ?_
  have ha := pathEnvelope (hs.2.trans hw.time.small) (t := t) z
  have hb := mul_le_mul he ha (mul_nonneg (zero_le_one.trans hx) (exp_pos _).le) (sq_nonneg _)
  have hc := mul_le_mul_of_nonneg_left hb (mul_nonneg (by positivity : 0 ≤ 1+gasLogConst) pathRateNonneg)
  unfold W entropyRate gasMajor pathRate at *
  exact le_trans (le_of_eq (by ring)) (hc.trans_eq (by ring))
end P23081
