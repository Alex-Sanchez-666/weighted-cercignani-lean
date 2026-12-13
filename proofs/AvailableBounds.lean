import InsertParticle
open MeasureTheory Real Set Filter Metric
namespace P23081

theorem avoidMeasureMeas (d : ℝ) (n : ℕ) :
    Measurable (fun x : Fin n → R3 => maxwellLaw.real (avoid d x)) := by
  let s := {z : (Fin n → R3) × R3 | ∀ i, d < ‖z.2-z.1 i‖}
  have hs : MeasurableSet s := by
    simp only [s,setOf_forall]
    exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const (by fun_prop)
  have he (x : Fin n → R3) : avoid d x = Prod.mk x ⁻¹' s := by
    ext y
    simp [s,avoid,mem_closedBall,dist_eq_norm]
  simp_rw [he,Measure.real]
  exact (measurable_measure_prodMk_left hs).ennreal_toReal

theorem availableBounds {d : ℝ} (hd : 0 ≤ d) (n : ℕ) :
    available d n * (1 - n*(excludedCoeff*d^3)) ≤ available d (n+1) ∧
    available d (n+1) ≤ available d n := by
  have hi : Integrable (fun x => maxwellLaw.real (avoid d x)) (sample maxwellLaw n) := by
    apply Integrable.of_bound (avoidMeasureMeas d n).aestronglyMeasurable 1
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg]
    exact measureReal_le_one
  rw [insertFormula]
  constructor
  · have h := setIntegral_mono_on (integrableOn_const (C := 1 - n*(excludedCoeff*d^3)))
      hi.integrableOn (allowedMeas d n) (fun x _ => avoidLower hd x)
    rw [setIntegral_const,smul_eq_mul] at h
    exact h
  · have h := setIntegral_mono_on hi.integrableOn (integrableOn_const (C := (1:ℝ)))
      (allowedMeas d n) (fun x _ => measureReal_le_one)
    rw [setIntegral_const,smul_eq_mul,mul_one] at h
    exact h
end P23081
