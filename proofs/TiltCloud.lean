import TiltPowers
open MeasureTheory Real Set Filter Topology
open scoped ContDiff
namespace P23081

noncomputable def tiltMean {X : Type*} [MeasurableSpace X] (P : Measure X) (Z : X → ℝ) (t : ℝ) :=
  ∫ x, Complex.exp (halfLine t * Z x) ∂P

theorem rootInt {X : Type*} [MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P]
    {Z : X → ℝ} (hz : Measurable Z) (hi : Integrable (fun x => exp (Z x)) P)
    (he : (∫ x, exp (Z x) ∂P) = 1) :
    Integrable (fun x => exp (Z x/2)) P ∧ (∫ x, exp (Z x/2) ∂P) ≤ 1 := by
  have ha : Integrable (fun x => (exp (Z x)+1)/2) P := (hi.add (integrable_const _)).div_const _
  have hb (x : X) : exp (Z x/2) ≤ (exp (Z x)+1)/2 := by
    rw [Real.exp_half]
    nlinarith [Real.sq_sqrt (exp_pos (Z x)).le,sq_nonneg (√(exp (Z x))-1)]
  have hc : Integrable (fun x => exp (Z x/2)) P := by
    apply ha.mono'
    · apply Measurable.aestronglyMeasurable; fun_prop
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_pos (exp_pos _)]
    exact hb x
  refine ⟨hc,(integral_mono hc ha hb).trans_eq ?_⟩
  rw [integral_div,integral_add hi (integrable_const _),he]
  simp

theorem likelihoodRoot {X : Type*} [MeasurableSpace X] {P Q : Measure X}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {Z : X → ℝ} (hz : Measurable Z)
    (he : Q = P.withDensity (fun x => ENNReal.ofReal (exp (Z x)))) :
    Integrable (fun x => exp (Z x/2)) P ∧ (∫ x, exp (Z x/2) ∂P) ≤ 1 := by
  have ht : Q univ = 1 := measure_univ
  rw [he,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at ht
  have hi : Integrable (fun x => exp (Z x)) P := by
    simpa only [ENNReal.toReal_ofReal (exp_pos _).le] using
      integrable_toReal_of_lintegral_ne_top hz.exp.ennreal_ofReal.aemeasurable
        (ht.trans_ne ENNReal.one_ne_top)
  apply rootInt hz hi
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => (exp_pos _).le)] at ht
  simpa only [ENNReal.toReal_ofReal (integral_nonneg fun _ => (exp_pos _).le),
    ENNReal.toReal_one] using congrArg ENNReal.toReal ht

theorem tiltMeanInt {X : Type*} [MeasurableSpace X] {P : Measure X} {Z : X → ℝ}
    (hz : Measurable Z) (hi : Integrable (fun x => exp (Z x/2)) P) (t : ℝ) :
    Integrable (fun x => Complex.exp (halfLine t * Z x)) P := by
  apply hi.mono'
  · apply Measurable.aestronglyMeasurable; fun_prop
  exact Eventually.of_forall fun x => (halfNorm t (Z x)).le

theorem sampleTilt (h : R3 → ℝ) (t e : ℝ) (n : ℕ) :
    tiltMean (sample maxwellLaw n) (logRatio (perturb h e)) t = (singleTilt h t e)^n := by
  have he (x : Fin n → R3) : Complex.exp (halfLine t * logRatio (perturb h e) x) =
      ∏ i, tilt (halfLine t) (e*h (x i)) := by
    simp only [logRatio,Complex.ofReal_sum,Finset.mul_sum,Complex.exp_sum,tilt,perturb]
  unfold tiltMean sample
  simp_rw [he]
  rw [integral_fintype_prod_eq_pow (fun x => tilt (halfLine t) (e*h x)),Fintype.card_fin]
  rfl
end P23081
