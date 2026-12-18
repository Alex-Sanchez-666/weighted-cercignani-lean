import PickEvent
open MeasureTheory Real Set Filter
namespace P23081
variable {s n : ℕ} {E : Set (GasTuple s)} {d : ℝ}

theorem pickSector (P : Measure GasState) [IsProbabilityMeasure P] (hd : 0 < d)
    (hE : MeasurableSet E) (n : ℕ) :
    poissonWeight (d^2)⁻¹ (n+s) *
      (∫⁻ z in separatedTuples d (n+s), pickCost d E (packSector (n+s) z) ∂sample P (n+s)) ≤
    sample P s (E ∩ separatedTuples d s) *
      (poissonWeight (d^2)⁻¹ n * sample P n (separatedTuples d n)) := by
  let u := fun (i : Fin s ↪ Fin (n+s)) (z : GasTuple (n+s)) =>
    E.indicator (1 : GasTuple s → ENNReal) (z ∘ i)
  have hu (i) : Measurable (u i) :=
    (measurable_const.indicator hE).comp (show Measurable (fun z : GasTuple (n+s) => z ∘ i) by
      apply measurable_pi_lambda; intro j; exact measurable_pi_apply _)
  have hb (i) : (∫⁻ z in separatedTuples d (n+s), u i z ∂sample P (n+s)) ≤
      sample P s (E ∩ separatedTuples d s) * sample P n (separatedTuples d n) := by
    have hm : Measurable (fun z : GasTuple (n+s) => z ∘ i) := by
      apply measurable_pi_lambda; intro j; exact measurable_pi_apply _
    have he : u i = {z | z ∘ i ∈ E}.indicator (1 : GasTuple (n+s) → ENNReal) := by
      funext z
      by_cases h : z ∘ i ∈ E <;> simp [u,h]
    have hset : MeasurableSet {z : GasTuple (n+s) | z ∘ i ∈ E} := hm hE
    rw [he,lintegral_indicator hset]; simp only [Pi.one_apply,setLIntegral_one,Measure.restrict_apply hset]
    exact pickBound P d i hE
  change poissonWeight _ _ * (∫⁻ z in separatedTuples d (n+s),
    ENNReal.ofReal ((d^2)^s) * ∑ i, u i z ∂sample P (n+s)) ≤ _
  rw [lintegral_const_mul _ (Finset.measurable_fun_sum _ (fun i _ => hu i)),
    lintegral_finset_sum _ (fun i _ => hu i)]
  refine (mul_le_mul_left' (mul_le_mul_left' (Finset.sum_le_sum (fun i _ => hb i)) _) _).trans ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_embedding_eq,Fintype.card_fin,
    Fintype.card_fin,nsmul_eq_mul,← mul_assoc,← mul_assoc,poissonPick hd]
  exact le_of_eq (by ac_rfl)
end P23081
