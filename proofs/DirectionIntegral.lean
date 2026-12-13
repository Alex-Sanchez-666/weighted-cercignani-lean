import RelativeForm
open MeasureTheory Real Set Filter
open scoped NNReal
namespace P23081

noncomputable def directionCost (K : Kernel) (g : R3 → ℝ) (c : R3) (r : ℝ) :=
  ∫⁻ x, dirRow (scatterRate K) (sumProfile g c r) x ∂surface

noncomputable def rateFiber (K : Kernel) (g : R3 → ℝ) (p : R3 × R3) :=
  ∫⁻ y, ENNReal.ofReal (fullRate K g (p,y)) ∂surface

theorem rateRadial (K : Kernel) (g : R3 → ℝ) (c : R3) {r : ℝ} (hr : 0 < r) :
    (∫⁻ x, rateFiber K g (splitPair c (r • x)) ∂surface) =
      ENNReal.ofReal (thermalFactor K.γ c r)*directionCost K g c r := by
  rw [directionCost,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr_ae
  filter_upwards [surfaceUnit] with x hx
  rw [dirRow,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_congr (fullRateSplit K g c hr hx)

theorem fullRateNonneg (K : Kernel) (g : R3 → ℝ) (z : SpherePhase) :
    0 ≤ fullRate K g z := by
  have hm := Mpos z.1.1
  have hn := Mpos z.1.2
  simp only [fullRate,sphereKernel,formPair,symmetricKernel,symAngular]
  positivity

theorem formDirections (K : Kernel) {g : R3 → ℝ} {C : ℝ≥0} (hl : LipschitzWith C g) :
    ENNReal.ofReal (sphereQ K g) = ∫⁻ c, ∫⁻ r in Ioi (0:ℝ),
      ENNReal.ofReal (r^2)*(ENNReal.ofReal (thermalFactor K.γ c r)*directionCost K g c r) := by
  have hg := hl.continuous.measurable
  have hm : Measurable (fullRate K g) :=
    sphereKernelMeas _ (formPairMeas _ hg)
  have hi : Integrable (fullRate K g) sphereBase := sphereQInt _ hl
  have hf : Measurable (rateFiber K g) := Measurable.lintegral_prod_right hm.ennreal_ofReal
  rw [← symmetricQ K hg]
  change ENNReal.ofReal (∫ z, fullRate K g z ∂sphereBase) = _
  rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall (fullRateNonneg K g)),
    sphereBase,lintegral_prod _ hm.ennreal_ofReal.aemeasurable]
  change (∫⁻ p, rateFiber K g p ∂(volume : Measure R3).prod volume) = _
  rw [relativeVolume hf]
  apply lintegral_congr
  intro c
  rw [sphereRadial (F := fun u => rateFiber K g (splitPair c u)) (by unfold splitPair; fun_prop)]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  rw [rateRadial K g c hr]
end P23081
