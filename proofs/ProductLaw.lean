import BayesLimit
import Mathlib.MeasureTheory.Integral.Pi
open MeasureTheory Set Real
namespace P23081
variable {X : Type*} [MeasurableSpace X] {P Q : Measure X}
  [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {p : X → ℝ}

noncomputable def sample (P : Measure X) (n : ℕ) := Measure.pi (fun _ : Fin n => P)
instance sampleProb (P : Measure X) [IsProbabilityMeasure P] (n : ℕ) :
    IsProbabilityMeasure (sample P n) := by unfold sample; infer_instance

noncomputable def logRatio (p : X → ℝ) {n : ℕ} (x : Fin n → X) :=
  ∑ i, log (p (x i))

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
theorem logRatioMeas (hp : Measurable p) (n : ℕ) :
    Measurable (fun x : Fin n → X => logRatio p x) := by
  unfold logRatio
  fun_prop

omit [MeasurableSpace X] in
theorem expRatio {n : ℕ} (hp : ∀ x, 0 < p x) (x : Fin n → X) :
    exp (logRatio p x) = ∏ i, p (x i) := by
  simp [logRatio,exp_sum,exp_log (hp _)]

theorem ratioInt (hp : ∀ x, 0 < p x) (hi : Integrable p P) (n : ℕ) :
    Integrable (fun x => exp (logRatio p x)) (sample P n) := by
  simp_rw [expRatio hp]
  exact Integrable.fintype_prod (f := fun _ : Fin n => p) (fun _ => hi)

theorem productLaw (hp : ∀ x, 0 < p x) (hi : Integrable p P)
    (hq : Q = P.withDensity (fun x => ENNReal.ofReal (p x))) (n : ℕ) :
    sample Q n = (sample P n).withDensity (fun x => ENNReal.ofReal (exp (logRatio p x))) := by
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
    ← ofReal_integral_eq_lintegral_ofReal (ratioInt hp hi n).integrableOn
      (Filter.Eventually.of_forall (fun x => (exp_pos _).le))]
  unfold sample
  rw [Measure.restrict_pi_pi]
  simp_rw [expRatio hp]
  rw [integral_fintype_prod_eq_prod (fun _ : Fin n => p),
    ENNReal.ofReal_prod_of_nonneg (fun _ _ => integral_nonneg (fun x => (hp x).le))]
  apply Finset.prod_congr rfl
  intro i _
  rw [hq,withDensity_apply _ (hs i),← ofReal_integral_eq_lintegral_ofReal hi.integrableOn
    (Filter.Eventually.of_forall (fun x => (hp x).le))]

theorem productEntropy (hi : Integrable (fun x => log (p x)) Q) (n : ℕ) :
    (∫ x, logRatio p x ∂sample Q n) = n * (∫ x, log (p x) ∂Q) := by
  have h (i : Fin n) : Integrable (fun x : Fin n → X => log (p (x i))) (sample Q n) :=
    integrable_comp_eval (μ := fun _ : Fin n => Q) (i := i) hi
  unfold logRatio
  rw [integral_finset_sum _ (fun i _ => h i)]
  have he (i : Fin n) : (∫ x, log (p (x i)) ∂sample Q n) = ∫ x, log (p x) ∂Q :=
    integral_comp_eval (μ := fun _ : Fin n => Q) (i := i) hi.aestronglyMeasurable
  simp [he]
end P23081
