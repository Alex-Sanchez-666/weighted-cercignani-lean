import CountMoments
open MeasureTheory Real Set Filter
namespace P23081
variable {a d : ℝ} (Q : Measure R3) [IsProbabilityMeasure Q]

theorem countObservable (ha : 0 ≤ a) {F : ℕ → ℝ} (hn : ∀ n, 0 ≤ F n)
    (hi : Summable (fun n => probN a d n * F n)) :
    Integrable (fun z : Cloud => F z.1) (ensemble (hardCenters a d) Q) ∧
    (∫ z, F z.1 ∂ensemble (hardCenters a d) Q) = ∑' n, probN a d n * F n := by
  letI := hardFinite ha d
  have hm : Measurable (fun z : Cloud => F z.1) :=
    cloudMeas fun n => by change Measurable (fun _ : Sector n => F n); fun_prop
  have ht : (∫⁻ z, ENNReal.ofReal (F z.1) ∂ensemble (hardCenters a d) Q) =
      ENNReal.ofReal (∑' n, probN a d n * F n) := by
    rw [ensemble,lintegral_sum_measure, ENNReal.ofReal_tsum_of_nonneg
      (fun n => mul_nonneg (probNnonneg _ _ _) (hn n)) hi]
    apply tsum_congr
    intro n
    rw [lintegral_map hm.ennreal_ofReal (sectorMeas n)]
    change (∫⁻ _ : Sector n, ENNReal.ofReal (F n) ∂(hardCenters a d n).prod (sample Q n)) = _
    rw [lintegral_const,← univ_prod_univ,Measure.prod_prod,show sample Q n univ = 1 from measure_univ,
      mul_one,ENNReal.ofReal_mul (probNnonneg _ _ _),probN,Measure.real,
      ENNReal.ofReal_toReal (measure_ne_top _ _),mul_comm]
  have hj : Integrable (fun z : Cloud => F z.1) (ensemble (hardCenters a d) Q) := by
    simpa only [ENNReal.toReal_ofReal (hn _)] using
      integrable_toReal_of_lintegral_ne_top hm.ennreal_ofReal.aemeasurable
        (ht.trans_ne ENNReal.ofReal_ne_top)
  refine ⟨hj,?_⟩
  rw [ensembleIntegral hm hj]
  simp [probN,integral_const,smul_eq_mul]

theorem countSquare (ha : 0 ≤ a) (hd : 0 ≤ d) :
    Integrable (fun z => count z ^ 2) (ensemble (hardCenters a d) Q) ∧
    (∫ z, count z ^ 2 ∂ensemble (hardCenters a d) Q) = secondN a d :=
  countObservable Q ha (F := fun n => (n:ℝ)^2) (fun _ => sq_nonneg _) (secondBounds ha hd).1
end P23081
