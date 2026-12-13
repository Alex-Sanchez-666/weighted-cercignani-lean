import GasProduction
open MeasureTheory Real Set Filter
namespace P23081

noncomputable def broadPairMass := ∫ z, broadPair z ∂base
noncomputable def budgetRate (A : ℝ) := dissRate A*broadPairMass*(∫ x, broad x)
variable {T e A B t : ℝ} {h : R3 → ℝ} {f : GasField}

theorem CloudWindow.hardIntegral (hw : CloudWindow h T e A B f) (ht : t ∈ Icc 0 T) (x : R3) :
    Integrable (hardTerm f t x) base ∧
    D hardSection (f t x) ∈ Icc 0 (dissRate A*e^2*broadPairMass*broad x) := by
  have hm : Measurable (hardTerm f t x) :=
    hardMeas hw.mild.control.meas measurable_const measurable_const measurable_id
  have hu := integrateBetween hm (broadPairInt.const_mul (dissRate A*e^2*broad x))
    (hw.hardBound ht x)
  rw [hardFormula]
  refine ⟨hu.1,hu.2.1,hu.2.2.trans_eq ?_⟩
  rw [integral_const_mul]
  unfold broadPairMass
  ring

theorem CloudWindow.productionBound (hw : CloudWindow h T e A B f) (ht : t ∈ Icc 0 T) :
    Integrable (fun x => D hardSection (f t x)) ∧
    gasProduction f t ∈ Icc 0 (budgetRate A*e^2) := by
  have hm : Measurable (fun x => D hardSection (f t x)) :=
    hardDMeas hw.mild.control.meas measurable_const measurable_id
  have hu := integrateBetween hm (broadInt.const_mul (dissRate A*e^2*broadPairMass))
    (Eventually.of_forall fun x => (hw.hardIntegral ht x).2)
  refine ⟨hu.1,hu.2.1,hu.2.2.trans_eq ?_⟩
  rw [integral_const_mul]
  unfold budgetRate
  ring

theorem CloudWindow.budgetBound (hw : CloudWindow h T e A B f) :
    IntegrableOn (gasProduction f) (Ioc 0 T) ∧
    gasBudget f T ∈ Icc 0 (T*budgetRate A*e^2) := by
  have hu := integrateBetween (productionMeas hw.mild.control.meas)
    (integrable_const (μ := volume.restrict (Ioc 0 T)) (budgetRate A*e^2))
    ((ae_restrict_mem measurableSet_Ioc).mono fun t ht =>
      (hw.productionBound ⟨ht.1.le,ht.2⟩).2)
  refine ⟨hu.1,hu.2.1,hu.2.2.trans_eq ?_⟩
  simp [integral_const,Measure.real,Real.volume_Ioc,hw.time.pos.le,mul_assoc]

theorem uniformUpperBudget {h : R3 → ℝ} (hp : GasProfile h) :
    ∃ U δ A B C : ℝ, 0 < U ∧ 0 < δ ∧ 0 < A ∧ 0 < B ∧ 0 < C ∧
    ∀ T ∈ Ioc 0 U, ∀ e ∈ Ioc 0 δ, ∃ f, CloudWindow h T e A B f ∧
      gasBudget f T ∈ Icc 0 (C*e^2) := by
  obtain ⟨U,δ,A,B,hU,hδ,hA,hB,hw⟩ := cloudWindowExists hp
  refine ⟨U,δ,A,B,U*|budgetRate A|+1,hU,hδ,hA,hB,by positivity,fun T ht e he => ?_⟩
  obtain ⟨f,hf⟩ := hw T ht e he
  have hu := hf.budgetBound.2
  refine ⟨f,hf,hu.1,hu.2.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg e))⟩
  exact (mul_le_mul_of_nonneg_left (le_abs_self _) ht.1.le).trans
    ((mul_le_mul_of_nonneg_right ht.2 (abs_nonneg _)).trans (by linarith))
end P23081
