import PairReweight
open MeasureTheory Real Set Filter
namespace P23081
variable {g : R3 → ℝ} {x y : R3}

variable {F : PairState → ENNReal}

theorem kernelPairTransform (K : Kernel) {S : PairState → PairState}
    (hs : MeasurePreserving S pairLaw pairLaw)
    (h : ∀ z, pairRatio K (S (pairMap z)) = pairRatio K (pairMap z)) (hm : Measurable F) :
    (∫⁻ z, F (S (pairMap z)) ∂collisionMeasure K) =
      ∫⁻ z, F (pairMap z) ∂collisionMeasure K := by
  have he : ∀ᵐ p ∂pairLaw, pairRatio K (S p) = pairRatio K p := by
    rw [pairLaw]
    apply ae_map_iff pairMapMeas.aemeasurable
      (measurableSet_eq_fun ((pairRatioMeas K).comp hs.measurable) (pairRatioMeas K)) |>.mpr
    exact Eventually.of_forall h
  change (∫⁻ z, (F ∘ S) (pairMap z) ∂collisionMeasure K) = _
  rw [← pairRatioLaw K (hm.comp hs.measurable),← pairRatioLaw K hm,
    ← hs.lintegral_comp ((pairRatioMeas K).ennreal_ofReal.mul hm)]
  apply lintegral_congr_ae
  filter_upwards [he] with p hp
  simp only [Function.comp_apply,hp]

theorem kernelExchange (K : Kernel) (hm : Measurable F) :
    (∫⁻ z, F (exchange (pairMap z)) ∂collisionMeasure K) =
      ∫⁻ z, F (pairMap z) ∂collisionMeasure K :=
  kernelPairTransform K hardSphereSymmetry.time (pairRatioTime K) hm

theorem kernelRelabel (K : Kernel) (hm : Measurable F) :
    (∫⁻ z, F (relabel (pairMap z)) ∂collisionMeasure K) =
      ∫⁻ z, F (pairMap z) ∂collisionMeasure K :=
  kernelPairTransform K hardSphereSymmetry.labels (fun z => pairRatioLabels K (pairMap z)) hm
end P23081
