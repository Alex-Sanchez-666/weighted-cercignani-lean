import FixedCost
open MeasureTheory Real Set Filter
namespace P23081
variable {g : R3 → ℝ} {x y : R3}

open scoped NNReal
variable {K : Kernel} {b : ℝ}

theorem fixedOverlap (ho : OverlapLower (scatterRate K) b) {C : ℝ≥0}
    (hl : LipschitzWith C g) (L : R3 ≃ₗᵢ[ℝ] R3) :
    ENNReal.ofReal b * fixedForm K.γ g L ≤ 4*ENNReal.ofReal (quadraticForm K g) := by
  have hm := hl.continuous.measurable
  rw [← sphereQEq _ hm,formDirections K hl,fixedRadial _ hm,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,← lintegral_const_mul' _ _ (by norm_num)]
  apply lintegral_mono
  intro c
  dsimp only
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,← lintegral_const_mul' _ _ (by norm_num)]
  apply lintegral_mono
  intro r
  dsimp only
  rw [mul_left_comm (ENNReal.ofReal b),mul_left_comm (4:ENNReal),
    mul_left_comm (ENNReal.ofReal b) (ENNReal.ofReal (thermalFactor _ _ _)),
    mul_left_comm (4:ENNReal) (ENNReal.ofReal (thermalFactor _ _ _))]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (fixedDirection (scatterRateMeas K) (sumProfileMeas hm c r) ho L) (zero_le _)) (zero_le _)

theorem fixedComparison (hk : CutoffRegime K ∨ ∃ ν, GrazingRegime K ν) :
    ∃ b : ℝ, 0 < b ∧ ∀ L : R3 ≃ₗᵢ[ℝ] R3, ∀ g : R3 → ℝ, ∀ {C : ℝ≥0},
      LipschitzWith C g → ENNReal.ofReal b * fixedForm K.γ g L ≤
        4*ENNReal.ofReal (quadraticForm K g) := by
  rcases hk with h|⟨ν,h⟩
  · obtain ⟨b,hb,ho⟩ := cutoffOverlap h
    exact ⟨b,hb,fun L _ _ hl => fixedOverlap ho hl L⟩
  obtain ⟨b,hb,ho⟩ := isoOverlap K
  obtain ⟨c,hc,ha⟩ := h.toIsotropic
  refine ⟨c*b,by positivity,?_⟩
  intro L g C hl
  have hi := angularDomination (K := K) (J := isotropicKernel K) rfl ha hl
  rw [ENNReal.ofReal_mul hc.le,mul_assoc]
  refine (mul_le_mul_of_nonneg_left (fixedOverlap ho hl L) (zero_le (ENNReal.ofReal c))).trans ?_
  rw [mul_left_comm,← ENNReal.ofReal_mul hc.le]
  exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hi) (zero_le _)
end P23081
