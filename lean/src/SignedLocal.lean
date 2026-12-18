import SignedTail
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}
lemma signed_local (d : ℕ) (R : ℝ) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : Vel d → ℝ,
    (∫⁻ v, coreFn R (field2 f) v) ≤ C * sqCost (perturb f) := by
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0:Vel d) R).exists_bound_of_continuousOn
    ((bell_cont.inv₀ (fun x => (bell_pos x).ne')).pow 2).continuousOn
  refine ⟨ENNReal.ofReal (max C 0),ENNReal.ofReal_ne_top,fun f => ?_⟩
  rw [sqCost,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono; intro x
  by_cases h : ‖x‖ ≤ R
  · have hc := hC x (by simpa using h)
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)] at hc
    dsimp only
    rw [coreFn,indicator_of_mem (show x ∈ {x | ‖x‖ ≤ R} from h),field2,
      ← ENNReal.ofReal_mul (le_max_right _ _),perturb,mul_pow,← mul_assoc]
    apply ENNReal.ofReal_le_ofReal
    apply le_mul_of_one_le_left (sq_nonneg _)
    apply le_trans _ (mul_le_mul_of_nonneg_right (hc.trans (le_max_left _ _)) (sq_nonneg _))
    rw [← mul_pow, inv_mul_cancel₀ (bell_pos x).ne',one_pow]
  simp [coreFn,h]


variable {P : ℝ → ℝ} {g : Vel d → ℝ} {γ : ℝ} {b : ℝ → ℝ}

lemma SqInt.damp (h : SqInt g) : SqInt (perturb g) := by
  refine ⟨bell_cont.measurable.mul h.meas,h.int.mono' (by
    exact ((bell_cont.measurable.mul h.meas).pow_const 2).aestronglyMeasurable) ?_⟩
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),perturb,mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (bell_pos _).le (bell_one _))

lemma Profile.signed_lift (h : Profile P) (d : ℕ) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ g : Vel d → ℝ,
    sqCost (liftE (perturb g)) ≤ K * fullCost g (wt P) := by
  obtain ⟨C,hC,hc⟩ := h.bell_floor (d:=d)
  refine ⟨ENNReal.ofReal C,by finiteness,?_⟩
  intro g
  rw [fullCost,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono; intro x
  dsimp only [liftE,perturb,sqWeighted,wt,field2]
  rw [mul_pow,mul_pow,← mul_assoc, ENNReal.ofReal_mul (by positivity : 0 ≤ ‖x‖^2 * bell x^2),
    ← mul_assoc, ← ENNReal.ofReal_mul hC.le]
  exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (hc x)) (zero_le _)


lemma Angular.linear_bound (h : Angular d b) (γ : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {g : Vel d → ℝ}, SqInt g →
      fullCost g (wt (rawA d (fun _ => b) γ)) ≤
        C * (dirForm (product γ b) (changePair g) + sqCost (perturb g)) := by
  obtain ⟨C,hC,R,_,hc⟩ := h.family.linear_tail (h.profiles γ).1
  obtain ⟨A,hA,ha⟩ := signed_local d R
  refine ⟨C*(1+A),by finiteness,fun {g} hf => ?_⟩
  refine (hc hf).trans ((mul_le_mul_of_nonneg_left (add_le_add le_rfl (ha g))
    (zero_le _)).trans ?_)
  rw [mul_assoc C, add_mul,one_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add le_self_add
    (mul_le_mul_of_nonneg_left le_add_self (zero_le _))) (zero_le _)

end P23081.V3

