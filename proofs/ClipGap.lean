import InfiniteScale
open MeasureTheory Real Filter Set
namespace P23081

theorem clipGap (t : ℝ) :
    (1-clipExp t)^2 ≤ 2 * (exp t * (t-1) + 1) := by
  rcases le_total (exp t) 1 with h|h
  · have ht := (phiSharp (exp_pos t) h le_rfl (show exp t ∈ Icc (exp t) 1 from ⟨le_rfl,h⟩)).2
    rw [Phi,log_exp] at ht
    rw [clipExp,min_eq_right h]
    linarith
  have ht := Real.add_one_le_exp (-t)
  rw [exp_neg] at ht
  have he := mul_le_mul_of_nonneg_left ht (exp_pos t).le
  rw [mul_inv_cancel₀ (exp_pos t).ne'] at he
  rw [clipExp,min_eq_left h]
  linarith

theorem integratedGap {X : Type*} [MeasurableSpace X] {P Q : Measure X}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {Z : X → ℝ} (hz : Measurable Z)
    (he : Q = P.withDensity (fun x => ENNReal.ofReal (exp (Z x))))
    (hi : Integrable Z Q) :
    (1 - ∫ x, clipExp (Z x) ∂P)^2 ≤ 2 * ∫ x, Z x ∂Q := by
  let F := fun x => 1 - clipExp (Z x)
  have h₁ : Integrable F P := (integrable_const _).sub (clipInt hz)
  have h₂ : Integrable (fun x => F x ^ 2) P := by
    apply Integrable.of_bound (h₁.aestronglyMeasurable.pow _) 1
    filter_upwards with x
    have hu : 0 ≤ F x := sub_nonneg.mpr (min_le_left _ _)
    have hl : F x ≤ 1 := sub_le_self _ (by unfold clipExp; positivity)
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ hu hl
  have hj : Integrable (fun x => Z x - 1) Q := hi.sub (integrable_const _)
  have hw := hz.exp.ennreal_ofReal
  have hf : ∀ᵐ x ∂P, ENNReal.ofReal (exp (Z x)) < ⊤ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hk : Integrable (fun x => exp (Z x) * (Z x-1)) P := by
    rw [he,integrable_withDensity_iff_integrable_smul' hw hf] at hj
    simpa only [ENNReal.toReal_ofReal (exp_pos _).le,smul_eq_mul] using hj
  have hv : (∫ x, exp (Z x) * (Z x-1) ∂P) = (∫ x, Z x ∂Q) - 1 := by
    have ht := integral_withDensity_eq_integral_toReal_smul hw hf (fun x => Z x-1)
    rw [← he,integral_sub hi (integrable_const _)] at ht
    simpa [ENNReal.toReal_ofReal (exp_pos _).le] using ht.symm
  have hs := (meanSquareJensen h₁ h₂).trans (integral_mono h₂
    (((hk.add (integrable_const (1:ℝ)))).const_mul 2) (fun x => clipGap (Z x)))
  have ht : (∫ x, F x ∂P) = 1 - ∫ x, clipExp (Z x) ∂P := by
    unfold F
    rw [integral_sub (integrable_const _) (clipInt hz)]
    simp
  rw [ht,integral_const_mul] at hs
  simp only [Pi.add_apply] at hs
  rw [integral_add hk (integrable_const _),hv,integral_const,measureReal_univ_eq_one,one_smul] at hs
  linarith
end P23081
