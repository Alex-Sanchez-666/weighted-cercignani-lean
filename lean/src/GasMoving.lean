import GasRemainder
open MeasureTheory Real Set Filter
namespace P23081
noncomputable def movingEntropy (f : GasField) (t : ℝ) (a : R3 → ℝ) :=
  ∫ z : GasState, a z.2 * (f t z.1 z.2 * log (f t z.1 z.2/freeCloud t z.1 z.2))

noncomputable def movingRate (A : ℝ) := 3*A^2*cloudConst⁻¹*majorMass

variable {T e A t : ℝ} {h a : R3 → ℝ} {f : GasField}

theorem slowGasScore (hp : GasProfile h) : GasScore h slowScore := by
  refine ⟨by unfold slowScore speed; fun_prop,fun v => ?_,(scoreMoments hp).1⟩
  rw [abs_of_nonneg (scoreBounds v).1.1]
  linarith [(scoreBounds v).1.2,speed_one v]

theorem fastGasScore (hp : GasProfile h) : GasScore h fastScore := by
  refine ⟨by unfold fastScore speed; fun_prop,fun v => ?_,(scoreMoments hp).2⟩
  rw [abs_of_nonneg (by linarith [(scoreBounds v).2.1] : 0 ≤ fastScore v)]
  linarith [(scoreBounds v).2.2,speed_one v]

theorem powerGasScore (hp : GasProfile h) (q : ℝ) (hq : q = -1 ∨ q = 1) :
    GasScore h (fun v => speed v^q) := by
  rcases hq with rfl|rfl
  · simpa only [Real.rpow_neg_one] using (show GasScore h (fun v => (speed v)⁻¹) from slowGasScore hp)
  refine ⟨by simp only [Real.rpow_one]; unfold speed; fun_prop,fun v => ?_,hp.plus⟩
  rw [Real.rpow_one,abs_of_pos (speed_pos _)]
  linarith [speed_pos v]

theorem GasMild.moving (hf : GasMild h e T f) (hp : GasProfile h)
    (hT : GasTime T) (he : 0 < e) (hu : ∀ v, |e*h v| ≤ 1/2)
    (ha : 0 ≤ A) (hd : GasBound (f-freeCloud) T (A*e)) (ht : t ∈ Icc 0 T) (hs : GasScore h a) :
    Integrable (fun z : GasState => a z.2 * (f t z.1 z.2 * log (f t z.1 z.2/freeCloud t z.1 z.2))) ∧
    |movingEntropy f t a - signal (f t) t a| ≤ movingRate A*e^2 ∧
    |signal (f t) t a - e| ≤ signalRate A*t*e ∧
    |movingEntropy f t a - e| ≤ signalRate A*t*e + movingRate A*e^2 := by
  have hi := hf.signalError hp hT he ha hd ht hs
  have hj := hf.weightedRelative hT hu hd ht hs
  have hk : Integrable (fun z : GasState =>
      a z.2 * (f t z.1 z.2 * log (f t z.1 z.2/freeCloud t z.1 z.2))) := by
    simpa only [Pi.add_def,relativeTerm,mul_sub (a _),sub_add_cancel] using hj.1.add hi.1
  have hl : |movingEntropy f t a - signal (f t) t a| ≤ movingRate A*e^2 := by
    unfold movingEntropy signal
    rw [← integral_sub hk hi.1]
    simp only [← mul_sub]
    exact hj.2.trans_eq (by unfold movingRate; ring)
  refine ⟨hk,hl,hi.2,?_⟩
  rw [show movingEntropy f t a - e = (signal (f t) t a - e) +
    (movingEntropy f t a - signal (f t) t a) by ring]
  exact (abs_add_le _ _).trans (add_le_add hi.2 hl)

theorem GasMild.signalBounds (hf : GasMild h e T f) (hp : GasProfile h)
    (hT : GasTime T) (he : 0 < e) (ha : 0 ≤ A) (hd : GasBound (f-freeCloud) T (A*e))
    (ht : t ∈ Icc 0 T) (hs : GasScore h a) (hc : signalRate A*t ≤ 1/2) :
    signal (f t) t a ∈ Icc (1/2*e) (3/2*e) := by
  have hb := abs_le.mp (hf.signalError hp hT he ha hd ht hs).2
  constructor <;> linarith [mul_le_mul_of_nonneg_right hc he.le]
end P23081
