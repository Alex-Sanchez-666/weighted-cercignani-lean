import ProductLaw
open MeasureTheory Set Real
namespace P23081

abbrev Sector (n : ℕ) := (Fin n → R3) × (Fin n → R3)
abbrev Cloud := Σ n, Sector n
abbrev Centers := ∀ n : ℕ, Measure (Fin n → R3)

theorem sectorMeas (n : ℕ) : Measurable (Sigma.mk n : Sector n → Cloud) := by
  exact measurable_iff_le_map.mpr (iInf_le _ n)

theorem cloudMeas {Y : Type*} [MeasurableSpace Y] {f : Cloud → Y}
    (h : ∀ n : ℕ, Measurable (fun z : Sector n => f ⟨n,z⟩)) : Measurable f := by
  intro s hs
  rw [Sigma.instMeasurableSpace,MeasurableSpace.measurableSet_iInf]
  exact fun n => h n hs

noncomputable def ensemble (C : Centers) (P : Measure R3) : Measure Cloud :=
  Measure.sum (fun n => ((C n).prod (sample P n)).map (Sigma.mk n))

noncomputable def cloudZ (p : R3 → ℝ) (z : Cloud) := logRatio p z.2.2

theorem cloudZMeas {p : R3 → ℝ} (hp : Measurable p) : Measurable (cloudZ p) :=
  cloudMeas (fun n => (logRatioMeas hp n).comp measurable_snd)

variable {P Q : Measure R3} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {p : R3 → ℝ} (C : Centers)

theorem ensembleMass : ensemble C P univ = ∑' n, C n univ := by
  rw [ensemble,Measure.sum_apply _ MeasurableSet.univ]
  apply tsum_congr
  intro n
  rw [Measure.map_apply (sectorMeas n) MeasurableSet.univ,preimage_univ,
    ← univ_prod_univ,Measure.prod_prod,show sample P n univ = 1 from measure_univ,mul_one]

theorem ensembleLaw (hp : ∀ x, 0 < p x) (hm : Measurable p) (hi : Integrable p P)
    (hq : Q = P.withDensity (fun x => ENNReal.ofReal (p x))) :
    ensemble C Q = (ensemble C P).withDensity (fun z => ENNReal.ofReal (exp (cloudZ p z))) := by
  unfold ensemble
  rw [withDensity_sum]
  congr 1
  funext n
  rw [productLaw hp hi hq n,prod_withDensity_right ((logRatioMeas hm n).exp.ennreal_ofReal)]
  ext s hs
  rw [Measure.map_apply (sectorMeas n) hs,withDensity_apply _ ((sectorMeas n) hs),
    withDensity_apply _ hs,setLIntegral_map hs ((cloudZMeas hm).exp.ennreal_ofReal) (sectorMeas n)]
  rfl
end P23081
