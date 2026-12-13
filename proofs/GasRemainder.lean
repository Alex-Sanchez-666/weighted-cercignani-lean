import GasSignal
open MeasureTheory Real Set Filter
namespace P23081

theorem entropySandwich {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    0 ≤ u*log (u/v)-(u-v) ∧ u*log (u/v)-(u-v) ≤ (u-v)^2/v := by
  have h1 := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hv hu)) hu.le
  rw [log_div hv.ne' hu.ne'] at h1
  have h2 := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hu hv)) hu.le
  rw [log_div hu.ne' hv.ne'] at h2 ⊢
  constructor
  · rw [mul_sub,mul_sub,mul_div_cancel₀ _ hu.ne'] at h1
    linarith
  refine (sub_le_sub h2 (le_refl (u-v))).trans ?_
  apply le_of_eq
  field_simp

theorem squareEnvelope {t : ℝ} (ht : t ≤ 1/16) (x v : R3) :
    envelopeY t x v ^ 2 / freeCloud t x v ≤
      cloudConst⁻¹*exp (-(1/8)*cloudY t x v) := by
  rw [cloudFormula,envelopeY,sq,← exp_add,div_mul_eq_div_div_swap,← exp_sub,div_eq_inv_mul]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr cloudConstPos.le)
  apply exp_le_exp.mpr
  linarith [mul_le_mul_of_nonneg_right (decayLower ht) (cloudYNonneg t x v)]

noncomputable def relativeTerm (f : GasField) (t : ℝ) (z : GasState) :=
  f t z.1 z.2 * log (f t z.1 z.2/freeCloud t z.1 z.2) - (f t z.1 z.2-freeCloud t z.1 z.2)

variable {T e A t : ℝ} {h a : R3 → ℝ} {f : GasField}
theorem GasMild.relativeBound (hf : GasMild h e T f) (hT : GasTime T)
    (hu : ∀ v, |e*h v| ≤ 1/2) (hd : GasBound (f-freeCloud) T (A*e))
    (ht : t ∈ Icc 0 T) (z : GasState) :
    0 ≤ relativeTerm f t z ∧ relativeTerm f t z ≤
      (A*e)^2*cloudConst⁻¹*exp (-(1/8)*cloudY t z.1 z.2) := by
  have hs := entropySandwich (hf.strictPos hT hu ht z.1 z.2) (freePositive t z.1 z.2)
  refine ⟨hs.1,hs.2.trans ?_⟩
  have hh := pow_le_pow_left₀ (abs_nonneg _) (hd t ht z.1 z.2) 2
  simp only [Pi.sub_apply,sq_abs] at hh
  rw [mul_pow (A*e)] at hh
  refine (div_le_div_of_nonneg_right hh (freePositive t z.1 z.2).le).trans ?_
  rw [mul_div_assoc,mul_assoc ((A*e)^2) cloudConst⁻¹]
  exact mul_le_mul_of_nonneg_left (squareEnvelope (ht.2.trans hT.small) z.1 z.2) (sq_nonneg _)

theorem GasMild.weightedRelative (hf : GasMild h e T f) (hT : GasTime T)
    (hu : ∀ v, |e*h v| ≤ 1/2) (hd : GasBound (f-freeCloud) T (A*e))
    (ht : t ∈ Icc 0 T) (hs : GasScore h a) :
    Integrable (fun z : GasState => a z.2*relativeTerm f t z) ∧
    |∫ z : GasState, a z.2*relativeTerm f t z| ≤
      3*(A*e)^2*cloudConst⁻¹*majorMass := by
  apply majorEstimate (t := t)
  · have hm : Measurable (fun z : GasState => a z.2) := hs.meas.comp measurable_snd
    have hx := hf.sectionMeas t
    have hy := freeSectionMeas t
    exact hm.mul ((hx.mul (hx.div hy).log).sub (hx.sub hy))
  intro z
  have hr := hf.relativeBound hT hu hd ht z
  have hv := speed_one z.2
  have hb : |a z.2| ≤ 3*speed z.2^2 := (hs.bound z.2).trans (by nlinarith)
  rw [abs_mul,abs_of_nonneg hr.1]
  exact (mul_le_mul hb hr.2 hr.1 (by positivity)).trans_eq (by unfold gasMajor; ring)
end P23081
