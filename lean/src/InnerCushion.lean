import InnerRate
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}
namespace Speed

def cushion (Λ : ℝ → ℝ) (u p : Phase d) :=
  pillow (p.1-u.1) * (pillow (p.2-u.2) * (1 + ENNReal.ofReal (innerRate Λ (radius p))))

lemma cushion_int {γ : ℝ} {Λ : ℝ → ℝ} (hΛ : RadialFactor d γ Λ) (u : Phase d) :
    (∫⁻ p, cushion Λ u p) ≤ pillowMass d * (pillowMass d + innerMass d Λ) := by
  have hm : Measurable (cushion Λ u) := by
    unfold cushion
    have := hΛ.inner_meas
    fun_prop
  rw [show (volume : Measure (Phase d)) = volume.prod volume from rfl,
      lintegral_prod _ hm.aemeasurable]
  unfold pillowMass
  rw [← shifted_lint pillow_meas u.1,← lintegral_mul_const _
    (show Measurable (fun x => pillow (x-u.1)) by fun_prop)]
  apply lintegral_mono; intro x
  dsimp only [cushion]
  rw [lintegral_const_mul' _ _ (show pillow (x-u.1) ≠ ⊤ from ENNReal.ofReal_ne_top)]
  apply mul_le_mul_of_nonneg_left _ (zero_le _)
  calc
    _ ≤ ∫⁻ y, pillow (y-u.2) + ENNReal.ofReal (innerRate Λ ‖y-x‖) := by
      apply lintegral_mono; intro y
      change pillow (y-u.2) * (1 + ENNReal.ofReal (innerRate Λ (radius (x,y)))) ≤ _
      rw [radius,norm_sub_rev x y,mul_add,mul_one]
      exact add_le_add le_rfl (mul_le_of_le_one_left' (pillow_one _))
    _ = _ := by
      rw [lintegral_add_left (show Measurable (fun y => pillow (y-u.2)) by fun_prop),
        shifted_lint pillow_meas,shifted_lint pillow_meas,
        shifted_lint (show Measurable (fun y : Vel d => ENNReal.ofReal (innerRate Λ ‖y‖)) by
          exact (hΛ.inner_meas.comp measurable_norm).ennreal_ofReal)]
      rfl

end Speed
end P23081.V3

