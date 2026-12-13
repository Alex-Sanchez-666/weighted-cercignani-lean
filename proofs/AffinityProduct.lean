import Affinity
open MeasureTheory Real Set Filter
namespace P23081

theorem clipSqrt (t : ℝ) : clipExp t ≤ exp (t/2) := by
  rcases le_total 0 t with h|h
  · exact (min_le_left _ _).trans (one_le_exp_iff.mpr (by linarith))
  exact (min_le_right _ _).trans (Real.exp_le_exp.mpr (by linarith))

theorem productRisk {m L : ℝ} {p : R3 → ℝ} (hp : RatioClass m L p) (n : ℕ) :
    (∫ x, clipExp (logRatio p x) ∂sample maxwellLaw n) ≤ affinity p ^ n := by
  have hi := clipInt (P := sample maxwellLaw n) (logRatioMeas hp.smooth.continuous.measurable n)
  let f := fun x => √(p x)
  have hj : Integrable (fun x => ∏ i, f (x i)) (sample maxwellLaw n) :=
    Integrable.fintype_prod (f := fun _ : Fin n => f) (fun _ => sqrtInt hp)
  refine (integral_mono hi hj ?_).trans_eq ?_
  · intro x
    apply (clipSqrt (logRatio p x)).trans_eq
    rw [logRatio,Finset.sum_div,Real.exp_sum]
    apply Finset.prod_congr rfl
    intro i _
    rw [Real.exp_half,exp_log (hp.lower.trans_le (hp.bounds _).1)]
  · unfold sample
    rw [integral_fintype_prod_eq_pow f,Fintype.card_fin]
    rfl

theorem ensembleBound {C : Centers} [∀ n, IsFiniteMeasure (C n)]
    {F G : Cloud → ℝ} (hf : Measurable F) (hg : Measurable G)
    (hi : Integrable F (ensemble C maxwellLaw)) (hj : Integrable G (ensemble C maxwellLaw))
    (h : ∀ n (x : Fin n → R3), (∫ v, F ⟨n,x,v⟩ ∂sample maxwellLaw n) ≤
      ∫ v, G ⟨n,x,v⟩ ∂sample maxwellLaw n) :
    (∫ z, F z ∂ensemble C maxwellLaw) ≤ ∫ z, G z ∂ensemble C maxwellLaw := by
  unfold ensemble at *
  apply hasSum_le _ (hasSum_integral_measure hi) (hasSum_integral_measure hj)
  intro n
  have h₁ := (integrable_map_measure hf.aestronglyMeasurable
    (sectorMeas n).aemeasurable).mp (hi.mono_measure (Measure.le_sum _ n))
  have h₂ := (integrable_map_measure hg.aestronglyMeasurable
    (sectorMeas n).aemeasurable).mp (hj.mono_measure (Measure.le_sum _ n))
  rw [integral_map (sectorMeas n).aemeasurable hf.aestronglyMeasurable,
    integral_map (sectorMeas n).aemeasurable hg.aestronglyMeasurable]
  exact (integral_prod _ h₁).trans_le ((integral_mono h₁.integral_prod_left
    h₂.integral_prod_left (h n)).trans_eq (integral_prod _ h₂).symm)
end P23081
