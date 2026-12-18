import MarkDraw
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {s : ℕ} {δ t T e A B θ : ℝ} {h : R3 → ℝ} {f : GasField}
open InformationTheory

lemma mean_first (hd : 0 < δ) (Q : Measure R3) [IsProbabilityMeasure Q] (s : ℕ) :
    (∫⁻ z, ordinaryMark (s+1) 0 z ∂initialLaw δ Q) ≤
    ENNReal.ofReal (1+excludedCoeff*δ) *
      (ENNReal.ofReal ((s+1:ℕ):ℝ) * ∫⁻ x, ENNReal.ofReal (gasWeight 0 x) ∂maxwellLaw.prod Q) := by
  change (∫⁻ z, ordinaryMark (s+1) 0 z ∂Measure.sum (sectorLaw δ Q)) ≤ _
  have hz : (∫⁻ z, ordinaryMark (s+1) 0 z ∂sectorLaw δ Q 0) = 0 := by
    rw [sectorLaw,lintegral_map (ordinary_mark_meas _ _) (sectorMeas _)]
    simp [ordinaryMark]
  rw [lintegral_sum_measure,tsum_eq_zero_add' ENNReal.summable,hz,zero_add]
  refine (ENNReal.tsum_le_tsum (mean_sector hd Q s)).trans ?_
  rw [ENNReal.tsum_mul_right,← ENNReal.ofReal_tsum_of_nonneg (next_nonneg hd) (next_sum hd).1]
  exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (next_sum hd).2) (zero_le _)

lemma first_average (hw : CloudWindow h T e A B f) (hp : GasProfile h)
    (hd : 0 < δ) (s : ℕ) :
    (∫⁻ z, ordinaryMark (s+1) 0 z ∂initialEnsemble h e δ) ≤
    ENNReal.ofReal (1+excludedCoeff*δ) *
      ENNReal.ofReal (((s+1:ℕ):ℝ) * ∫ z, gasWeight 0 z*gasSection f 0 z) := by
  haveI := hw.prepared hp
  refine (mean_first hd (preparation (perturb h e)) s).trans ?_
  have hz : (0:ℝ) ∈ Icc 0 T := left_mem_Icc.mpr hw.time.pos.le
  have hn (x : GasState) : 0 ≤ gasSection f 0 x := hw.mild.nonneg 0 hz _ _
  rw [← hw.initialLaw hp,profileLaw,lintegral_withDensity_eq_lintegral_mul volume
    (show Measurable (gasSection f 0) from hw.mild.sectionMeas 0).ennreal_ofReal (weightMeas 0).ennreal_ofReal,
    ENNReal.ofReal_mul (Nat.cast_nonneg _),ofReal_integral_eq_lintegral_ofReal (hw.weightInt hz)
      (Eventually.of_forall fun x => mul_nonneg (zero_le_one.trans (weightOne 0 x)) (hn x))]
  apply le_of_eq
  congr 2
  apply lintegral_congr
  intro x
  simp only [Pi.mul_apply,mul_comm (gasWeight 0 x),ENNReal.ofReal_mul (hn x)]

end P23081.V3

