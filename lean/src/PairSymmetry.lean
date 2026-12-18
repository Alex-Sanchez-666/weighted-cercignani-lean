import PairDirections
open MeasureTheory Real Set Filter
namespace P23081
variable {F : PairState → ENNReal}

theorem exchangeMeas : Measurable exchange := measurable_swap
theorem relabelMeas : Measurable relabel := by unfold relabel; fun_prop

theorem directionsExchange (hm : Measurable F) (c : R3) (r : ℝ) :
    directions (F ∘ exchange) c r = directions F c r := by
  unfold directions
  rw [lintegral_lintegral_swap (f := directionTest F c r) (directionMeas hm c r).aemeasurable]
  apply lintegral_congr
  intro y
  apply lintegral_congr
  intro x
  simp only [directionTest,forwardCap,indicator,mem_setOf_eq,real_inner_comm x y,
    Function.comp_apply,exchange,endpoints,Prod.swap_prod_mk]

theorem surfaceNeg {H : R3 → ENNReal} (hm : Measurable H) :
    (∫⁻ x, H (-x) ∂surface) = ∫⁻ x, H x ∂surface :=
  surfaceIso (LinearIsometryEquiv.neg ℝ) hm

theorem directionsRelabel (hm : Measurable F) (c : R3) (r : ℝ) :
    directions (F ∘ relabel) c r = directions F c r := by
  have hh := directionMeas hm c r
  have ht : Measurable (fun x => ∫⁻ y, directionTest F c r x y ∂surface) :=
    Measurable.lintegral_prod_right hh
  unfold directions
  rw [← surfaceNeg ht]
  apply lintegral_congr
  intro x
  have hk : Measurable (fun y => directionTest F c r (-x) y) :=
    hh.comp (f := fun y => (-x,y)) (measurable_const.prodMk measurable_id)
  rw [← surfaceNeg hk]
  apply lintegral_congr
  intro y
  simp only [directionTest,forwardCap,indicator,mem_setOf_eq,inner_neg_left,inner_neg_right,neg_neg,
    Function.comp_apply,relabel,endpoints,splitPair,Prod.swap_prod_mk,smul_neg,
    sub_eq_add_neg]

theorem pairInvariant {S : PairState → PairState} (hs : Measurable S)
    (he : ∀ {F : PairState → ENNReal}, Measurable F → ∀ c r,
      directions (F ∘ S) c r = directions F c r) : MeasurePreserving S pairLaw pairLaw := by
  refine ⟨hs,?_⟩
  ext E hE
  let u := E.indicator (fun _ => (1:ENNReal))
  have hu : Measurable u := measurable_const.indicator hE
  have hh : (∫⁻ p, u p ∂pairLaw.map S) = ∫⁻ p, u p ∂pairLaw := by
    rw [lintegral_map hu hs]
    change (∫⁻ p, (u ∘ S) p ∂pairLaw) = _
    rw [pairDirections (hu.comp hs),pairDirections hu]
    simp_rw [he hu]
  simpa only [u,lintegral_indicator hE,lintegral_const,one_mul,Measure.restrict_apply_univ] using hh

theorem hardSphereSymmetry : CollisionSymmetry :=
  ⟨pairInvariant exchangeMeas directionsExchange,pairInvariant relabelMeas directionsRelabel⟩
end P23081
