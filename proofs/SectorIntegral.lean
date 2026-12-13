import SectorLaw
open MeasureTheory Set Real Filter
namespace P23081
noncomputable def count (z : Cloud) : ℝ := z.1
theorem countMeas : Measurable count := cloudMeas (fun n => by change Measurable (fun _ : Sector n => (n:ℝ)); fun_prop)

variable {C : Centers} [∀ n, IsFiniteMeasure (C n)] {Q : Measure R3} [IsProbabilityMeasure Q]

theorem ensembleIntegral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {F : Cloud → E} (hm : Measurable F) (hi : Integrable F (ensemble C Q)) :
    (∫ z, F z ∂ensemble C Q) =
    ∑' n, ∫ x, ∫ v, F ⟨n,x,v⟩ ∂sample Q n ∂C n := by
  unfold ensemble at hi ⊢
  rw [integral_sum_measure hi]
  apply tsum_congr
  intro n
  have hn := hi.mono_measure (Measure.le_sum _ n)
  have ht := (integrable_map_measure hm.aestronglyMeasurable
    (sectorMeas n).aemeasurable).mp hn
  rw [integral_map (sectorMeas n).aemeasurable hm.aestronglyMeasurable]
  exact integral_prod _ ht

theorem cloudCount (hi : Integrable count (ensemble C Q)) :
    (∫ z, count z ∂ensemble C Q) = ∑' n, (C n).real univ * n := by
  rw [ensembleIntegral countMeas hi]
  simp [count,integral_const,smul_eq_mul]

theorem cloudEntropy {p : R3 → ℝ} {B : ℝ} (hp : Measurable p)
    (hb : ∀ x, |log (p x)| ≤ B) (hi : Integrable count (ensemble C Q)) :
    (∫ z, cloudZ p z ∂ensemble C Q) =
    (∫ z, count z ∂ensemble C Q) * ∫ v, log (p v) ∂Q := by
  have hz : Integrable (cloudZ p) (ensemble C Q) := by
    apply (hi.mul_const B).mono' (cloudZMeas hp).aestronglyMeasurable
    filter_upwards with z
    unfold cloudZ logRatio count
    refine (norm_sum_le _ _).trans ?_
    simpa [Real.norm_eq_abs] using
      (Finset.sum_le_sum (s := Finset.univ) (fun (i : Fin z.1) _ => hb (z.2.2 i)))
  have hl : Integrable (fun x => log (p x)) Q := by
    exact (integrable_const B).mono' hp.log.aestronglyMeasurable
      (Eventually.of_forall (fun x => by simpa using hb x))
  rw [ensembleIntegral (cloudZMeas hp) hz,cloudCount hi,← tsum_mul_right]
  apply tsum_congr
  intro n
  simp [cloudZ,productEntropy hl,integral_const,smul_eq_mul,mul_assoc]
end P23081
