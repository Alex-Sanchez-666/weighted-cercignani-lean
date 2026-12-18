import ProjectionKL
open MeasureTheory InformationTheory Set Filter Real
namespace P23081

noncomputable def independentCloud (A : Measure ℕ) (U : Measure GasState) : Measure Cloud :=
  Measure.sum fun n => A {n} • (sample U n).map (packSector n)

theorem independentProb (A : Measure ℕ) (U : Measure GasState)
    [IsProbabilityMeasure A] [IsProbabilityMeasure U] :
    IsProbabilityMeasure (independentCloud A U) := by
  constructor
  rw [independentCloud,Measure.sum_apply _ MeasurableSet.univ]
  have he : ∑' n, A {n} = 1 := by
    rw [← measure_iUnion (f := fun n : ℕ => ({n} : Set ℕ)) (by intro i j hij; exact disjoint_singleton.mpr hij) (fun n => measurableSet_singleton n)]
    rw [show (⋃ n : ℕ, ({n} : Set ℕ)) = univ by ext n; simp,measure_univ]
  refine Eq.trans (tsum_congr fun n => ?_) he
  rw [Measure.smul_apply,Measure.map_apply (packSectorMeas n) MeasurableSet.univ,
    preimage_univ,measure_univ,smul_eq_mul,mul_one]

theorem poissonIndependent (a : ℝ) (U : Measure GasState) :
    poissonCloud a U = independentCloud (poissonLaw a) U := by
  unfold poissonCloud independentCloud
  congr 1
  funext n
  rw [poissonLaw,densityLaw,withDensity_apply _ (measurableSet_singleton n),lintegral_singleton,
    Measure.count_singleton,mul_one,poissonProb,ENNReal.ofReal_toReal]
  unfold poissonWeight
  exact ENNReal.ofReal_ne_top

theorem independentCountChange {A B : Measure ℕ} [IsProbabilityMeasure A] [IsProbabilityMeasure B]
    (ha : A ≪ B) (U : Measure GasState) :
    independentCloud A U = (independentCloud B U).withDensity (A.rnDeriv B ∘ Sigma.fst) := by
  unfold independentCloud
  rw [withDensity_sum]
  congr 1
  funext n
  have he : A {n} = A.rnDeriv B n * B {n} := by
    have hx := congrArg (fun M : Measure ℕ => M {n}) (Measure.withDensity_rnDeriv_eq A B ha)
    simpa only [withDensity_apply _ (measurableSet_singleton n),lintegral_singleton] using hx.symm
  rw [withDensity_smul_measure,he]
  ext E hE
  rw [Measure.smul_apply,Measure.smul_apply,withDensity_apply _ hE,
    setLIntegral_map hE ((Measure.measurable_rnDeriv A B).comp sectorCountMeas) (packSectorMeas n),
    Measure.map_apply (packSectorMeas n) hE,smul_eq_mul,smul_eq_mul]
  change _ = B {n} * ∫⁻ _ in (packSector n) ⁻¹' E, A.rnDeriv B n ∂sample U n
  rw [lintegral_const,Measure.restrict_apply_univ]
  ac_rfl
end P23081
