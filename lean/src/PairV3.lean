import HellingerV3
open MeasureTheory Real Filter Topology Set
open scoped ENNReal
noncomputable section
namespace P23081.V3
variable {d : ℕ}

theorem collision_norm (v w σ : Vel d) (hs : ‖σ‖ = 1) :
    ‖out v w σ‖^2 + ‖out v w (-σ)‖^2 = ‖v‖^2 + ‖w‖^2 := by
  unfold out
  rw [smul_neg,← sub_eq_add_neg,sq,sq,parallelogram_law_with_norm ℝ]
  simp only [norm_smul,
    hs,mul_one,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 2⁻¹),
    abs_of_nonneg (by positivity : 0 ≤ ‖v-w‖/2)]
  have h := parallelogram_law_with_norm ℝ v w
  nlinarith

theorem maxwell_product (v w σ : Vel d) (hs : ‖σ‖ = 1) :
    maxwell (out v w σ) * maxwell (out v w (-σ)) = maxwell v * maxwell w := by
  unfold maxwell
  rw [mul_mul_mul_comm, ← exp_add,mul_mul_mul_comm ((2*π)^(-(d:ℝ)/2)) (exp (-‖v‖^2/2)),
    ← exp_add,show -‖out v w σ‖^2/2 + -‖out v w (-σ)‖^2/2 =
      -‖v‖^2/2 + -‖w‖^2/2 by linarith [collision_norm v w σ hs]]

def fluct (f : Density d) (v w : Vel d) :=
  √(f v * f w) - √(maxwell v * maxwell w)

theorem fluct_decomp {f : Density d} (hf : ∀ v, 0 ≤ f v) (v w : Vel d) :
    fluct f v w = (√(f v) - √(maxwell v)) * √(f w) +
       √(maxwell v) * (√(f w) - √(maxwell w)) := by
  rw [fluct,Real.sqrt_mul (hf v),Real.sqrt_mul (maxwell_pos v).le]
  ring

theorem pair_bound (B : Kernel) {f : Density d} (hf : ∀ v, 0 ≤ f v) :
    (∫⁻ v, ∫⁻ w, ∫⁻ σ, ENNReal.ofReal (B ‖v-w‖ (angle (v-w) σ)) *
      ENNReal.ofReal ((fluct f v w - fluct f (out v w σ) (out v w (-σ)))^2)
        ∂(volume : Measure (Vel d)).toSphere) ≤ diss B f := by
  apply le_trans _ (sqrt_production B hf)
  apply lintegral_mono
  intro v
  apply lintegral_mono
  intro w
  apply lintegral_mono
  intro σ
  have hs : ‖(σ : Vel d)‖ = 1 := by simp
  dsimp only [fluct,sqDiff]
  rw [maxwell_product _ _ _ hs,sub_sub_sub_cancel_right]

theorem equilibrium (B : Kernel) : diss B (maxwell (d := d)) = 0 := by
  unfold diss
  have h (v w : Vel d) (σ : Metric.sphere (0 : Vel d) 1) :
      jump (maxwell v * maxwell w) (maxwell (out v w σ) * maxwell (out v w (-σ))) = 0 := by
    have hs : ‖(σ : Vel d)‖ = 1 := by simp
    rw [maxwell_product _ _ _ hs]
    simp [jump]
  simp [h]
end P23081.V3
