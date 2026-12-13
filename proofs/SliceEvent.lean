import TupleSlice
open MeasureTheory Set Filter
namespace P23081
variable {s n : ℕ} {w : Cloud → ENNReal} {E : Set (GasTuple s)}

theorem sliceEvent (hw : Measurable w) (hs : ExchangeableWeight w)
    (i : Fin s ↪ Fin (n+s)) (hE : MeasurableSet E) :
    (∫⁻ z : GasTuple (n+s), w (packSector (n+s) z) *
      E.indicator (1 : GasTuple s → ENNReal) (z ∘ i)) =
    ∫⁻ x in E, sliceMass w n x := by
  obtain ⟨e,he⟩ := completePick i
  let g := fun z : GasTuple s × GasTuple n =>
    joinWeight w z * E.indicator (1 : GasTuple s → ENNReal) z.1
  have hg : Measurable g := (joinMeas hw).mul ((measurable_const.indicator hE).comp measurable_fst)
  have hq (z : GasTuple (n+s)) : (tupleSplit e z).1 = z ∘ i := by
    change (fun j => z (e (.inl j))) = _
    funext j; rw [he]; rfl
  refine Eq.trans ?_ (((tupleSplitVolume e).lintegral_comp hg).trans ?_)
  · apply lintegral_congr
    intro z
    simp only [g,joinSplitWeight hs,hq]
  rw [lintegral_prod g hg.aemeasurable,← lintegral_indicator hE]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ E <;> simp [g,hx,sliceMass]

theorem sliceSector (hw : Measurable w) (hs : ExchangeableWeight w)
    {d : ℝ} (hd : 0 < d) (n : ℕ) (hE : MeasurableSet E) :
    poissonWeight (d^2)⁻¹ (n+s) * (∫⁻ z : GasTuple (n+s),
      w (packSector (n+s) z)*pickCost d E (packSector (n+s) z)) =
    poissonWeight (d^2)⁻¹ n * ∫⁻ x in E, sliceMass w n x := by
  let u := fun (i : Fin s ↪ Fin (n+s)) (z : GasTuple (n+s)) =>
    w (packSector (n+s) z)*E.indicator (1 : GasTuple s → ENNReal) (z ∘ i)
  have hm (i) : Measurable (u i) :=
    (hw.comp (packSectorMeas _)).mul ((measurable_const.indicator hE).comp
      (show Measurable (fun z : GasTuple (n+s) => z ∘ i) by
        apply measurable_pi_lambda; intro j; exact measurable_pi_apply _))
  have he (z : GasTuple (n+s)) : w (packSector (n+s) z)*pickCost d E (packSector (n+s) z) =
      ENNReal.ofReal ((d^2)^s) * ∑ i, u i z := by
    unfold pickCost
    rw [mul_left_comm,Finset.mul_sum]; rfl
  simp_rw [he]
  rw [lintegral_const_mul _ (Finset.measurable_fun_sum _ (fun i _ => hm i)),
    lintegral_finset_sum _ (fun i _ => hm i)]
  have hv (i) : (∫⁻ z, u i z) = ∫⁻ x in E, sliceMass w n x := sliceEvent hw hs i hE
  simp_rw [hv]
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_embedding_eq,Fintype.card_fin,
    Fintype.card_fin,nsmul_eq_mul,← mul_assoc,← mul_assoc,poissonPick hd]
end P23081
