import GasBound
open MeasureTheory Real Set Filter
namespace P23081

noncomputable def duhamel (g l : GasField) (t : ℝ) (x v : R3) :=
  ∫ s in Ioc 0 t, gasQ (g s (back t s x v)) (l s (back t s x v)) v

noncomputable def gasRate (T : ℝ) := gasConstant * (T+√T)

theorem gasRateSmall : Tendsto gasRate (nhds 0) (nhds 0) := by
  have hc : Continuous gasRate := by unfold gasRate; fun_prop
  simpa [gasRate] using hc.tendsto 0

theorem travelDecay (s t : ℝ) (x v : R3) :
    envelopeY s (back t s x v) v = envelopeY t x v * damping t (cloudY t x v) s := by
  rw [envelopeY,envelopeY,(cloudTravel t s x v).1,damping,← exp_add]
  unfold decay
  ring_nf

theorem duhamelBound {T A B : ℝ} {g l : GasField}
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hg : GasBound g T A) (hl : GasBound l T B)
    (hT : T ≤ 1/16) : GasBound (duhamel g l) T (gasRate T*A*B) := by
  intro t ht x v
  let C := gasConstant*A*B*envelopeY t x v
  have hp : 0 ≤ C := mul_nonneg (mul_nonneg (mul_nonneg gasConstantNonneg ha) hb) (exp_pos _).le
  have hi := ((dampingInt t (cloudY t x v)).const_mul (speed v)).const_mul C
  rw [duhamel,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hi ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [Real.norm_eq_abs]
    have hu := gasQBound ha hb hg hl hT ⟨hs.1.le,hs.2.trans ht.2⟩ (back t s x v) v
    rw [travelDecay] at hu
    exact hu.trans_eq (by unfold C; ring)
  rw [integral_const_mul]
  have hj := (cloudDamping ht.1 x v).trans (add_le_add ht.2 (sqrt_le_sqrt ht.2))
  refine (mul_le_mul_of_nonneg_left hj hp).trans_eq ?_
  unfold C gasRate
  ring

theorem freeBound {T : ℝ} : GasBound freeCloud T cloudConst := by
  intro t ht x v
  rw [abs_of_pos (freePositive _ _ _),cloudFormula]
  apply mul_le_mul_of_nonneg_left _ cloudConstPos.le
  apply exp_le_exp.mpr
  have hp : 0 ≤ cloudY t x v := by unfold cloudY; positivity
  unfold decay
  nlinarith [mul_nonneg ht.1 hp]

theorem freeMild (t : ℝ) (x v : R3) :
    freeCloud t x v = freeCloud 0 (back t 0 x v) v + duhamel freeCloud freeCloud t x v := by
  simp [duhamel,gasEquilibrium,(cloudTravel t 0 x v).2]

theorem initialTransportBound {h : R3 → ℝ} {e T : ℝ} (hh : ∀ v, |e*h v| ≤ 1/2) :
    GasBound (fun t x v => initialCloud h e (back t 0 x v) v) T (3/2*cloudConst) := by
  intro t ht x v
  dsimp only
  rw [initialCloud,(cloudTravel t 0 x v).2,abs_mul]
  have hp : |perturb h e v| ≤ 3/2 := by
    unfold perturb
    exact (abs_add_le _ _).trans (by rw [abs_one]; linarith [hh v])
  exact (mul_le_mul (freeBound t ht x v) hp (abs_nonneg _) (mul_pos cloudConstPos (exp_pos _)).le).trans_eq
    (by ring)
end P23081
