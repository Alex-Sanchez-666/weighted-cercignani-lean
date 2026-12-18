import TubeState
open MeasureTheory Real Set Filter
open scoped Classical
namespace P23081

theorem tubeStateIntegral (a v : R3) {d : ℝ} (hd : 0 < d) {b : Bool}
    {D : Set (R3 × ℝ × R3)} (hm : MeasurableSet D) (hs : tubeOneSide D v b)
    {g : GasState → ENNReal} (hg : Measurable g) :
    (∫⁻ p in tubeState a v d '' stateCut D, g p) =
      ∫⁻ w : R3, ∫⁻ r in Ioi (0:ℝ), ∫⁻ n, if (w,r,n) ∈ D then
        ENNReal.ofReal (d^2 * |inner ℝ (v-w) n|) * g (a + r • (v-w) - d • n,w) else 0 ∂surface := by
  have hM := tubeStateImage a v hd hm hs
  rw [← lintegral_indicator hM]
  change (∫⁻ p, _ ∂volume.prod volume) = _
  rw [lintegral_prod_symm _ (hg.indicator hM).aemeasurable]
  apply lintegral_congr
  intro w
  have hD : MeasurableSet {p : ℝ × R3 | (w,p) ∈ D} :=
    hm.preimage (measurable_const.prodMk measurable_id)
  have hw : Measurable (fun x : R3 => g (x,w)) :=
    hg.comp (measurable_id.prodMk measurable_const)
  refine Eq.trans ?_ (tubeCutIntegral a (v-w) hd hD (hs w) hw)
  have hp : Measurable (fun x : R3 => (x,w)) := by fun_prop
  rw [← tubeStateSlice,← lintegral_indicator (hM.preimage hp)]
  apply lintegral_congr
  intro x
  simp [indicator]
end P23081
