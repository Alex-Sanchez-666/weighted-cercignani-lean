import Symmetry
open MeasureTheory Set Real Filter Topology
namespace P23081

noncomputable def shear3 : (R3 × R3) ≃ᵐ (R3 × R3) where
  toFun z := (z.1,z.1+z.2)
  invFun z := (z.1,z.2-z.1)
  left_inv z := by simp
  right_inv z := by simp
  measurable_toFun := measurable_fst.prodMk (measurable_fst.add measurable_snd)
  measurable_invFun := measurable_fst.prodMk (measurable_snd.sub measurable_fst)

theorem fiberIntegral (K : Kernel) (F : Four) (hi : Integrable (radialTerm K F) base) :
    (∫ z, radialTerm K F z ∂base) = ∫ a, ∫ u, ∫ x, fiber K F (-u) a x ∂volume ∂volume ∂angles := by
  unfold base angles at *
  rw [integral_prod_symm _ hi]
  apply integral_congr_ae
  filter_upwards [hi.prod_left_ae] with a ha
  have hp : MeasurePreserving shear3 (volume.prod volume) (volume.prod volume) :=
    measurePreserving_prod_add volume volume
  have hu := hp.integrable_comp_of_integrable ha
  rw [← hp.integral_comp shear3.measurableEmbedding]
  change (∫ z, ((fun w => radialTerm K F (w,a)) ∘ shear3) z ∂volume.prod volume) = _
  rw [integral_prod_symm _ hu]
  simp [fiber,shear3]

noncomputable def speeds (F : Four) (z : Phase) :=
  F ‖z.1.1‖ ‖z.1.2‖ ‖z.1.1+jump z‖ ‖z.1.2-jump z‖

theorem densityInt (K : Kernel) (F : Four) (hi : Integrable (speeds F) (collisionMeasure K)) :
    Integrable (radialTerm K F) base := by
  have h := (integrable_withDensity_iff_integrable_smul' (weight_meas K).ennreal_ofReal
     (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))).mp hi
  apply h.congr
  filter_upwards with z
  rw [ENNReal.toReal_ofReal (weight_nonneg K z)]
  rfl

theorem speedIntegral (K : Kernel) (F : Four) :
    (∫ z, speeds F z ∂collisionMeasure K) = (∫ z, radialTerm K F z ∂base) := by
  unfold collisionMeasure
  rw [integral_withDensity_eq_integral_toReal_smul (weight_meas K).ennreal_ofReal
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)) (speeds F)]
  apply integral_congr_ae
  filter_upwards with z
  rw [ENNReal.toReal_ofReal (weight_nonneg K z)]
  rfl

theorem radialSymmetry (K : Kernel) (F G : Four)
    (hf : Integrable (speeds F) (collisionMeasure K))
    (hg : Integrable (speeds G) (collisionMeasure K))
    (he : (G = fun r s v w => F v w r s) ∨ (G = fun r s v w => F s r w v)) :
    (∫ z, speeds F z ∂collisionMeasure K) = ∫ z, speeds G z ∂collisionMeasure K := by
  rw [speedIntegral,speedIntegral,fiberIntegral _ _ (densityInt K F hf),
    fiberIntegral _ _ (densityInt K G hg)]
  apply integral_congr_ae
  filter_upwards with a
  apply integral_congr_ae
  filter_upwards with u
  rcases he with rfl|rfl
  · exact reverseFiber _ _ _ _
  · exact exchangeFiber _ _ _ _
end P23081
