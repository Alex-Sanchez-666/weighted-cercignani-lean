import GasMajorant
open MeasureTheory Real Set Filter
namespace P23081
theorem cloudYNonneg (t : ℝ) (x v : R3) : 0 ≤ cloudY t x v := by unfold cloudY; positivity

theorem envelopeWide {s t : ℝ} (hs : s ≤ 1/16) (x v : R3) :
    envelopeY s (back t s x v) v ≤ exp (-(1/8)*cloudY t x v) := by
  rw [envelopeY,(cloudTravel t s x v).1]
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith [decayLower hs])
    (cloudYNonneg _ _ _))

theorem duhamelLinear {g l : GasField} {T A B t : ℝ} (hg : GasControl g T A)
    (hl : GasControl l T B) (hT : GasTime T) (ht : t ∈ Icc 0 T) (x v : R3) :
    |duhamel g l t x v| ≤ t*(gasConstant*A*B*speed v*exp (-(1/8)*cloudY t x v)) := by
  let C := gasConstant*A*B*speed v
  have hc : 0 ≤ C := mul_nonneg (mul_nonneg (mul_nonneg gasConstantNonneg hg.pos) hl.pos)
    (speed_pos v).le
  rw [duhamel,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (integrable_const (μ := volume.restrict (Ioc 0 t))
    (C*exp (-(1/8)*cloudY t x v))) ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [Real.norm_eq_abs]
    have hu : s ∈ Icc 0 T := ⟨hs.1.le,hs.2.trans ht.2⟩
    exact (gasQBound hg.pos hl.pos hg.bound hl.bound hT.small hu (back t s x v) v).trans
      (mul_le_mul_of_nonneg_left (envelopeWide (hu.2.trans hT.small) x v) hc)
  simp [C,integral_const,Measure.real,Real.volume_Ioc,ht.1]

variable {T e A t : ℝ} {h : R3 → ℝ} {f : GasField}
theorem GasMild.linearError (hf : GasMild h e T f) (hT : GasTime T) (he : 0 < e)
    (ha : 0 ≤ A) (hd : GasBound (f-freeCloud) T (A*e)) (ht : t ∈ Icc 0 T)
    (x v : R3) :
    |(f t x v - freeCloud t x v)-freeCloud t x v*(e*h v)| ≤
      2*lossCoeff*A*t*e*(speed v*exp (-(1/8)*cloudY t x v)) := by
  have hu := gasSub hf.control.meas (freeControl (T := T)).meas (mul_nonneg ha he.le) hd
  rw [hf.delta t ht,add_sub_cancel_left,duhamelSplit hf.control freeControl hu hT.small ht x v]
  refine (abs_add_le _ _).trans ((add_le_add (duhamelLinear hu hf.control hT ht x v)
    (duhamelLinear freeControl hu hT ht x v)).trans_eq ?_)
  unfold lossCoeff
  ring
end P23081
