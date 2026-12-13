import SectorDifference
open MeasureTheory Real Set Filter
namespace P23081

def packSector (n : ℕ) (z : Fin n → GasState) : Cloud :=
  ⟨n,fun i => (z i).1,fun i => (z i).2⟩

theorem packSectorMeas (n : ℕ) : Measurable (packSector n) := by
  apply (sectorMeas n).comp
    (g := Sigma.mk n) (f := fun z : Fin n → GasState => ((fun i => (z i).1),(fun i => (z i).2)))
  fun_prop

noncomputable def poissonCloud (a : ℝ) (P : Measure GasState) : Measure Cloud :=
  Measure.sum (fun n => poissonWeight a n • (sample P n).map (packSector n))

noncomputable def sectorVolume (δ : ℝ) := poissonCloud (δ^2)⁻¹ volume
noncomputable def profileLaw (u : GasState → ℝ) :=
  volume.withDensity (fun z => ENNReal.ofReal (u z))

theorem poissonCloudProb {a : ℝ} (ha : 0 ≤ a) (P : Measure GasState) [IsProbabilityMeasure P] :
    IsProbabilityMeasure (poissonCloud a P) := by
  constructor
  rw [poissonCloud,Measure.sum_apply _ MeasurableSet.univ]
  refine Eq.trans (tsum_congr fun n => ?_) (poissonSum ha)
  rw [Measure.smul_apply,Measure.map_apply (packSectorMeas n) MeasurableSet.univ,
    preimage_univ,measure_univ,smul_eq_mul,mul_one]

variable {u : GasState → ℝ}
theorem profileLawProb (hu : ∀ z, 0 < u z) (hi : Integrable u) (hn : (∫ z, u z) = 1) :
    IsProbabilityMeasure (profileLaw u) := by
  constructor
  rw [profileLaw,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun z => (hu z).le),
    hn,ENNReal.ofReal_one]

theorem profileSample (hu : ∀ z, 0 < u z) (hi : Integrable u) (n : ℕ) :
    sample (profileLaw u) n = (sample volume n).withDensity
      (fun z : Fin n → GasState => ENNReal.ofReal (exp (logRatio u z))) := by
  have hj : Integrable (fun z : Fin n → GasState => exp (logRatio u z)) (sample volume n) := by
    simp_rw [expRatio hu]
    exact Integrable.fintype_prod (f := fun _ : Fin n => u) (fun _ => hi)
  haveI : IsFiniteMeasure (profileLaw u) := by
    constructor
    rw [profileLaw,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun z => (hu z).le)]
    exact ENNReal.ofReal_lt_top
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
    ← ofReal_integral_eq_lintegral_ofReal hj.integrableOn
      (Eventually.of_forall (fun x => (exp_pos _).le))]
  unfold sample
  rw [Measure.restrict_pi_pi]
  simp_rw [expRatio hu]
  rw [integral_fintype_prod_eq_prod (fun _ : Fin n => u),
    ENNReal.ofReal_prod_of_nonneg (fun _ _ => integral_nonneg (fun x => (hu x).le))]
  apply Finset.prod_congr rfl
  intro i _
  rw [profileLaw,withDensity_apply _ (hs i),← ofReal_integral_eq_lintegral_ofReal hi.integrableOn
    (Eventually.of_forall (fun x => (hu x).le))]

theorem kineticReference (δ : ℝ) (hm : Measurable u) (hu : ∀ z, 0 < u z) (hi : Integrable u) :
    kineticRef (sectorVolume δ) u = poissonCloud (δ^2)⁻¹ (profileLaw u) := by
  unfold kineticRef tiltRef sectorVolume poissonCloud
  rw [withDensity_sum]
  congr 1
  funext n
  rw [withDensity_smul_measure,profileSample hu hi n]
  congr 1
  ext s hs
  rw [withDensity_apply _ hs,setLIntegral_map hs (particleSumMeas hm.log).exp.ennreal_ofReal
    (packSectorMeas n),Measure.map_apply (packSectorMeas n) hs,
    withDensity_apply _ ((packSectorMeas n) hs)]
  rfl
end P23081
