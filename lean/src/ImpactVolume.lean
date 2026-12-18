import VelocityTangent
open MeasureTheory Real Set Filter
namespace P23081
variable {N : ℕ} {d : ℝ} {i j : Fin N}

def goodExit (d : ℝ) (i j : Fin N) : Set (GasTuple N) :=
  {z | i ≠ j ∧ qa i j z ≠ 0 ∧ 0 < grazingEq d i j z}

theorem goodExitMeas (d : ℝ) (i j : Fin N) : MeasurableSet (goodExit d i j) := by
  have ha : Continuous (qa i j) := by unfold qa sepV; fun_prop
  have hg : Continuous (grazingEq d i j) := by unfold grazingEq qa qb qc sepV sepX; fun_prop
  exact measurableSet_setOf.mpr (measurable_const.and
    ((measurableSet_setOf.mp (isClosed_eq ha continuous_const).isOpen_compl.measurableSet).and
      (measurableSet_setOf.mp (isOpen_lt continuous_const hg).measurableSet)))

theorem undoMeas (d : ℝ) (i j : Fin N) : Measurable (undoHit d i j) := by
  have ht : Measurable (exitRoot d i j) := by unfold exitRoot grazingEq qa qb qc sepX sepV; fun_prop
  have hn : Measurable (exitNormal d i j) := by unfold exitNormal sepX sepV; fun_prop
  apply measurable_pi_lambda
  intro k
  unfold undoHit bounce kick
  split_ifs <;> fun_prop

theorem undoVolume (hd : 0 < d) {S : Set (GasTuple N)} (hs : S ⊆ goodExit d i j) :
    sample volume N (undoHit d i j '' S) ≤ sample volume N S := by
  let μ := sample (volume : Measure GasState) N
  haveI : (volume : Measure GasState).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure R3) (volume : Measure R3)
  haveI : μ.IsAddHaarMeasure := Measure.pi.isAddHaarMeasure (fun _ : Fin N => (volume : Measure GasState))
  let E := toMeasurable μ S ∩ goodExit d i j
  have hm : MeasurableSet E := (measurableSet_toMeasurable _ _).inter (goodExitMeas _ _ _)
  have he : S ⊆ E := subset_inter (subset_toMeasurable _ _) hs
  have ht (z) (hz : z ∈ E) : transverse d i j z := ⟨hz.2.2.1,hz.2.2.2.ne'⟩
  refine (measure_mono (image_mono he)).trans ?_
  refine (addHaar_image_le_lintegral_abs_det_fderiv μ hm
    (fun z hz => (undoDiff (ht z hz)).hasFDerivAt.hasFDerivWithinAt)).trans ?_
  have hh : ∀ᵐ z ∂μ.restrict E, ENNReal.ofReal |(fderiv ℝ (undoHit d i j) z).det| = 1 := by
    filter_upwards [ae_restrict_mem hm] with z hz
    rw [undoJacobian hd hz.2.1 (ht z hz) hz.2.2.2,ENNReal.ofReal_one]
  rw [lintegral_congr_ae hh,setLIntegral_one]
  exact (measure_mono inter_subset_left).trans_eq (measure_toMeasurable S)

theorem BinaryHit.good {x v w : Fin N → R3} {n : R3} (h : BinaryHit d x v w i j n)
    (hd : 0 < d) (t : ℝ) : intercept t x w ∈ goodExit d i j := by
  let z := intercept t x w
  obtain ⟨ht,he⟩ := h.exit hd t
  refine ⟨h.1,ht.1,?_⟩
  have ha : d = ‖sepX i j z+t • sepV i j z‖ := by rw [interceptSep,h.distance hd]
  have hq := contactQuadratic i j z ha
  have heq : grazingEq d i j z = (qb i j z + 2*qa i j z*t)^2 := by
    unfold grazingEq
    linear_combination -4 * qa i j z * hq
  exact lt_of_le_of_ne (heq.symm ▸ sq_nonneg _) ht.2.symm
end P23081
