import InformationExpansion
open MeasureTheory Set Filter
namespace P23081

noncomputable def oscillate (t x : ℝ) : ℂ := Complex.exp ((t*x:ℝ) * Complex.I)

theorem oscillateNorm (t x : ℝ) : ‖oscillate t x‖ = 1 := by
  simp [oscillate,Complex.norm_exp]

theorem sampleFourier (P : Measure R3) [IsProbabilityMeasure P] (p : R3 → ℝ)
    (n : ℕ) (t : ℝ) :
    (∫ x, oscillate t (logRatio p x) ∂sample P n) =
     (∫ x, oscillate t (Real.log (p x)) ∂P)^n := by
  have h (x : Fin n → R3) : oscillate t (logRatio p x) =
      ∏ i, oscillate t (Real.log (p (x i))) := by
    simp only [oscillate,logRatio,Finset.mul_sum,Complex.ofReal_sum,Finset.sum_mul,Complex.exp_sum]
  simp_rw [h]
  unfold sample
  rw [integral_fintype_prod_eq_pow (fun x => oscillate t (Real.log (p x))),Fintype.card_fin]

theorem cloudFourier {C : Centers} [∀ n, IsFiniteMeasure (C n)]
    (hc : (∑' n, C n univ) = 1) {p : R3 → ℝ} (hp : Measurable p) (t : ℝ) :
    (∫ z, oscillate t (cloudZ p z) ∂ensemble C maxwellLaw) =
    ∑' n, (C n).real univ • (∫ v, oscillate t (Real.log (p v)) ∂maxwellLaw)^n := by
  letI := cloudProb maxwellLaw hc
  have hm : Measurable (fun z => oscillate t (cloudZ p z)) := by
    have := cloudZMeas hp
    unfold oscillate
    fun_prop
  have hi : Integrable (fun z => oscillate t (cloudZ p z)) (ensemble C maxwellLaw) :=
    Integrable.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall fun _ => (oscillateNorm _ _).le)
  rw [ensembleIntegral hm hi]
  apply tsum_congr
  intro n
  simp only [cloudZ,sampleFourier,integral_const]
end P23081
