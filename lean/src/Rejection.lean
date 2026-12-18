import UniqueHit
open MeasureTheory Real Set Metric Filter
namespace P23081

noncomputable def rejected (d : ℝ) (n : ℕ) :=
  {z : R3 × (Fin n → R3) | z.2 ∈ hit d d z.1 n}

theorem rejectedMeas (d : ℝ) (n : ℕ) : MeasurableSet (rejected d n) := by
  change MeasurableSet {z : R3 × (Fin n → R3) | z.2 ∈ allowed d n ∧ ∃ i, ‖z.1-z.2 i‖ ≤ d}
  simp only [setOf_and,setOf_exists]
  exact (measurable_snd (allowedMeas _ _)).inter
    (MeasurableSet.iUnion fun i => measurableSet_le (by fun_prop) measurable_const)

theorem hitProbMeas (d : ℝ) (n : ℕ) : Measurable (fun y => hitProb d d y n) := by
  exact (measurable_measure_prodMk_left (ν := sample maxwellLaw n) (rejectedMeas d n)).ennreal_toReal

theorem hitProbInt (d : ℝ) (n : ℕ) : Integrable (fun y => hitProb d d y n) maxwellLaw := by
  refine Integrable.of_bound (hitProbMeas d n).aestronglyMeasurable 1 ?_
  filter_upwards with y
  rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ hitProb d d y n from measureReal_nonneg)]
  exact measureReal_le_one

theorem rejectedMass (d : ℝ) (n : ℕ) :
    available d n - available d (n+1) = ∫ y, hitProb d d y n ∂maxwellLaw := by
  let F := (rejected d n).indicator (fun _ => (1:ℝ))
  have hi : Integrable F (maxwellLaw.prod (sample maxwellLaw n)) :=
    (integrable_const _).indicator (rejectedMeas d n)
  have he (y : R3) : hitProb d d y n = ∫ x, F (y,x) ∂sample maxwellLaw n := by
    rw [hitProb,probIndicator (hitMeas _ _ _ _)]
    apply integral_congr_ae
    filter_upwards with x
    simp [F,rejected,Set.indicator]
  simp_rw [he]
  rw [integral_integral_swap (f := fun y x => F (y,x)) hi,insertFormula]
  have hj : Integrable (fun x => maxwellLaw.real (avoid d x)) (sample maxwellLaw n) := by
    apply Integrable.of_bound (avoidMeasureMeas d n).aestronglyMeasurable 1
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg]
    exact measureReal_le_one
  have ha : available d n = ∫ _ in allowed d n, (1:ℝ) ∂sample maxwellLaw n := by
    rw [setIntegral_const,smul_eq_mul,mul_one]; rfl
  rw [ha,← integral_sub (integrable_const (μ := (sample maxwellLaw n).restrict (allowed d n)) (1:ℝ)) hj.integrableOn,
    ← integral_indicator (allowedMeas d n)]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ allowed d n
  · rw [indicator_of_mem hx,← measureReal_univ_eq_one (μ := maxwellLaw),
      ← measureReal_compl (avoidMeas d x),probIndicator (avoidMeas d x).compl]
    apply integral_congr_ae
    filter_upwards with y
    simp [F,rejected,hit,hx,avoid,Set.indicator,mem_closedBall,dist_eq_norm]
  simp [F,rejected,hit,hx,Set.indicator]
end P23081
