import SurfaceLaw
open MeasureTheory Real Set Filter
namespace P23081
instance surfaceFinite : IsFiniteMeasure surface := by
  constructor
  rw [surface,Measure.map_apply sphere_cont.measurable MeasurableSet.univ,preimage_univ,
    withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  refine lt_of_le_of_lt (lintegral_mono (g := fun _ => (1:ENNReal))
    fun z => by simpa using ENNReal.ofReal_le_ofReal (sin_le_one z.1)) ?_
  rw [lintegral_const,one_mul]
  unfold fullAngles
  exact measure_lt_top _ _

theorem surfaceIso (L : R3 ≃ₗᵢ[ℝ] R3) {F : R3 → ENNReal} (hm : Measurable F) :
    (∫⁻ u, F (L u) ∂surface) = ∫⁻ u, F u ∂surface := by
  rw [← coneIntegral (F := fun u => F (L u)) (hm.comp L.continuous.measurable),
    ← coneIntegral hm,← L.measurePreserving.lintegral_comp (coneMeas hm)]
  apply lintegral_congr
  intro x
  simp [coneTest,map_smul]

noncomputable def reflectIso (d : R3) : R3 ≃ₗᵢ[ℝ] R3 :=
  LinearIsometryEquiv.ofSurjective
    ({ toFun := refl d
       map_add' := by
         intro x y
         simp only [refl,inner_add_left,mul_add,add_div,add_smul]
         abel
       map_smul' := by
         intro c x
         simp only [refl,real_inner_smul_left,RingHom.id_apply,smul_sub,smul_smul]
         rw [show 2*(c*inner ℝ x d)/‖d‖^2 = c*(2*inner ℝ x d/‖d‖^2) by ring]
       norm_map' := by
         intro x
         exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (refl_sq d x) } : R3 →ₗᵢ[ℝ] R3)
    (by
      intro x
      refine ⟨refl d x,?_⟩
      change refl d (refl d x) = x
      by_cases h : d = 0
      · simp [h,refl]
      have hn := norm_ne_zero_iff.mpr h
      unfold refl
      rw [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,
        div_mul_cancel₀ _ (by positivity : ‖d‖^2 ≠ 0),sub_sub,← add_smul]
      ring_nf
      simp)
end P23081
