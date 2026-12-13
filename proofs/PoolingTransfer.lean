import Pooling
open MeasureTheory Real Filter Set
namespace P23081
variable {P : Measure Cloud} {U : Measure GasState} [IsProbabilityMeasure U] {n : ℝ}

theorem Pooling.all (h : Pooling P U n) {p : GasState → Prop} (hm : MeasurableSet {x | p x}) :
    (∀ᵐ z ∂P, ∀ i : Fin z.1, p (z.2.1 i,z.2.2 i)) ↔ ∀ᵐ x ∂U, p x := by
  let a := {x | p x}ᶜ.indicator (fun _ => (1:ℝ))
  have ha (x) : 0 ≤ a x := indicator_nonneg (fun _ _ => zero_le_one) _
  have he (x) : a x = 0 ↔ p x := by
    by_cases hx : p x <;> simp [a,hx]
  have hi : Integrable a U := (integrable_const _).indicator hm.compl
  obtain ⟨hj,hv⟩ := h.test a (measurable_const.indicator hm.compl) hi
  have hz (z : Cloud) : particleSum a z = 0 ↔ ∀ i : Fin z.1, p (z.2.1 i,z.2.2 i) := by
    rw [particleSum,Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => ha _)]
    simp only [Finset.mem_univ,true_implies,he]
  have hn : 0 ≤ particleSum a := fun _ => Finset.sum_nonneg fun _ _ => ha _
  have hh : (particleSum a =ᵐ[P] 0) ↔ a =ᵐ[U] 0 := by
    rw [← integral_eq_zero_iff_of_nonneg hn hj,← integral_eq_zero_iff_of_nonneg ha hi,hv,
      mul_eq_zero,or_iff_right h.pos.ne']
  simp only [EventuallyEq,Pi.zero_apply,hz,he] at hh
  exact hh

theorem Pooling.signed (h : Pooling P U n) {a : GasState → ℝ} (hm : Measurable a)
    (hp : Integrable (fun x => max (a x) 0) U) :
    Integrable (particleSum a) P ↔ Integrable a U := by
  refine ⟨fun hi => ?_,fun hi => (h.test a hm hi).1⟩
  have ht := (h.test _ (hm.max measurable_const) hp).1
  have he : particleSum (fun x => |a x|) = fun z =>
      2*particleSum (fun x => max (a x) 0) z - particleSum a z := by
    funext z
    unfold particleSum
    rw [Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only
    generalize a (z.2.1 i,z.2.2 i) = x
    rcases le_total 0 x with hx|hx
    · rw [abs_of_nonneg hx,max_eq_left hx]; ring
    · rw [abs_of_nonpos hx,max_eq_right hx]; ring
  have hj := h.reflect hm.abs (fun x => abs_nonneg _) (by rw [he]; exact (ht.const_mul 2).sub hi)
  exact hj.mono' hm.aestronglyMeasurable (Eventually.of_forall fun _ => le_of_eq (Real.norm_eq_abs _))
end P23081
