import InitialCost
open MeasureTheory Real Set Filter
namespace P23081
def zipPhase (n : ℕ) (z : Sector n) (i : Fin n) : GasState := (z.1 i,z.2 i)
theorem zipMeas (n : ℕ) : Measurable (zipPhase n) := by unfold zipPhase; fun_prop

theorem sectionMass {P Q : Measure R3} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {s : Set GasState} (hs : MeasurableSet s) :
    (P.prod Q) s = ENNReal.ofReal (∫ x, Q.real (Prod.mk x ⁻¹' s) ∂P) := by
  have hm := (measurable_measure_prodMk_left (ν := Q) hs).ennreal_toReal
  have hi : Integrable (fun x => Q.real (Prod.mk x ⁻¹' s)) P := by
    refine Integrable.of_bound hm.aestronglyMeasurable 1 ?_
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg]
    exact measureReal_le_one
  rw [Measure.prod_apply hs,ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall fun _ => measureReal_nonneg)]
  simp [Measure.real,ENNReal.ofReal_toReal (measure_ne_top _ _)]

theorem samplePairs (P Q : Measure R3) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (n : ℕ) : sample (P.prod Q) n = ((sample P n).prod (sample Q n)).map (zipPhase n) := by
  apply Measure.pi_eq
  intro s hs
  let g := fun i (x : R3) => Q.real (Prod.mk x ⁻¹' s i)
  have hi (i : Fin n) : Integrable (g i) P := by
    refine Integrable.of_bound (measurable_measure_prodMk_left (ν := Q) (hs i)).ennreal_toReal.aestronglyMeasurable 1 ?_
    filter_upwards with x
    unfold g
    rw [Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg]
    exact measureReal_le_one
  have hj : Integrable (fun x : Fin n → R3 => ∏ i, g i (x i)) (sample P n) :=
    Integrable.fintype_prod (f := g) hi
  rw [Measure.map_apply (zipMeas n) (MeasurableSet.univ_pi hs),
    Measure.prod_apply ((zipMeas n) (MeasurableSet.univ_pi hs))]
  have he (x : Fin n → R3) :
      (sample Q n) (Prod.mk x ⁻¹' (zipPhase n ⁻¹' univ.pi s)) =
      ENNReal.ofReal (∏ i, g i (x i)) := by
    change (sample Q n) (univ.pi fun i => Prod.mk (x i) ⁻¹' s i) = _
    rw [sample,Measure.pi_pi,ENNReal.ofReal_prod_of_nonneg (fun _ _ => measureReal_nonneg)]
    simp [Measure.real,ENNReal.ofReal_toReal (measure_ne_top _ _)]
  simp_rw [he]
  rw [← ofReal_integral_eq_lintegral_ofReal hj (Eventually.of_forall fun _ =>
    Finset.prod_nonneg fun _ _ => measureReal_nonneg)]
  unfold sample
  rw [integral_fintype_prod_eq_prod g,ENNReal.ofReal_prod_of_nonneg
    (fun _ _ => integral_nonneg fun _ => measureReal_nonneg)]
  exact Finset.prod_congr rfl fun i _ => (sectionMass (P := P) (Q := Q) (hs i)).symm

theorem poissonSplit (a : ℝ) (P : Measure R3) [IsProbabilityMeasure P] :
    poissonCloud a (maxwellLaw.prod P) = ensemble (freeCenters a) P := by
  unfold poissonCloud ensemble freeCenters
  congr 1
  funext n
  rw [samplePairs,Measure.map_map (packSectorMeas n) (zipMeas n),Measure.prod_smul_left,Measure.map_smul]
  rfl
end P23081
