import RegimeNull
import SurfaceInvariance
open MeasureTheory Real Set Filter
namespace P23081
variable {g : R3 → ℝ} {x y : R3}

theorem fixedDirection {W : R3 → R3 → ENNReal} {b : ℝ}
    (hW : Measurable (Function.uncurry W)) (hg : Measurable g)
    (ho : OverlapLower W b) (L : R3 ≃ₗᵢ[ℝ] R3) :
    ENNReal.ofReal b * (∫⁻ x, dirDiff g x (L x) ∂surface) ≤
      4*(∫⁻ x, dirRow W g x ∂surface) := by
  have hm : Measurable (dirRow W g) := by
    apply Measurable.lintegral_prod_right
    exact hW.mul (((hg.comp measurable_snd).sub (hg.comp measurable_fst)).pow_const 2).ennreal_ofReal
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (lintegral_mono_ae (surfaceUnit.mono fun x hx =>
    overlapStep hW hg ho x (L x) hx (by rw [L.norm_map,hx]))).trans ?_
  rw [lintegral_const_mul' _ _ (by norm_num),lintegral_add_left hm,surfaceIso L hm]
  exact le_of_eq (by ring)

theorem isoOverlap (K : Kernel) :
    ∃ b : ℝ, 0 < b ∧ OverlapLower (scatterRate (isotropicKernel K)) b := by
  let c := ENNReal.ofReal (1/4) * surface univ
  have hf : c ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  have hn : c ≠ 0 := mul_ne_zero (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
    (Measure.measure_univ_ne_zero.mpr surfaceNotZero)
  refine ⟨c.toReal,ENNReal.toReal_pos hn hf,?_⟩
  intro x y _ _
  have he (x z : R3) : scatterRate (isotropicKernel K) x z = ENNReal.ofReal (1/4) := by
    norm_num [scatterRate,isotropicKernel,hardSection,symAngular]
  simp only [he,min_self,lintegral_const,ENNReal.ofReal_toReal hf]
  exact le_rfl
end P23081
