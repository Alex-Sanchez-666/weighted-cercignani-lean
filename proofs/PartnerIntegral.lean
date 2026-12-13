import PartnerEvent
open MeasureTheory Real Set
open scoped Classical
namespace P23081
variable {k : ℕ} {b : Bool} {d : ℝ} {D : Set (GasTuple k × R3 × ℝ × R3)}

theorem partnerEventIntegral (a v : R3) (hd : 0 < d) (j : Fin (k+1)) (hm : MeasurableSet D)
    (hs : ∀ y, tubeOneSide {q | (y,q) ∈ D} v b)
    {g : GasTuple (k+1) → ENNReal} (hg : Measurable g) :
    (∫⁻ z in partnerEvent a v d j D, g z) =
      ∫⁻ y : GasTuple k, ∫⁻ w : R3, ∫⁻ r in Ioi (0:ℝ), ∫⁻ n,
        if (y,w,r,n) ∈ D then ENNReal.ofReal (d^2 * |inner ℝ (v-w) n|) *
          g (insertPartner j (a + r • (v-w) - d • n,w) y) else 0 ∂surface := by
  have hM := partnerEventMeas a v hd j hm hs
  rw [← lintegral_indicator hM,partnerIntegral j (hg.indicator hM)]
  apply lintegral_congr
  intro y
  have hp : Measurable (fun p => insertPartner j p y) :=
    (splitPartner j).symm.measurable.comp (measurable_id.prodMk measurable_const)
  have hD : MeasurableSet {q | (y,q) ∈ D} :=
    hm.preimage (measurable_const.prodMk measurable_id)
  refine Eq.trans ?_ (tubeStateIntegral a v hd hD (hs y) (hg.comp hp))
  rw [← partnerEventInsert,← lintegral_indicator (hM.preimage hp)]
  apply lintegral_congr
  intro p
  simp [indicator]
end P23081
