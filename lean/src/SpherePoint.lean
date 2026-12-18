import JumpReal
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {f : R3 → ℝ}

theorem sphere_point (K : P23081.Kernel) (hf : ∀ x, 0 < f x) (v w σ : R3)
    (ha : angle (v-w) σ ∈ Ioo 0 π) :
    let U := sphereKernel K (entropyPair K f) ((v,w),σ)
    0 ≤ U ∧ ENNReal.ofReal U = (4:ℝ≥0∞)⁻¹ *
      (ENNReal.ofReal (‖v-w‖^K.γ * K.b (angle (v-w) σ)) * eventJump f v w σ) := by
  have hx := mul_pos (hf v) (hf w)
  have hy := mul_pos (hf (out v w σ)) (hf (out v w (-σ)))
  have hb := K.pos _ ⟨ha.1,ha.2.le⟩
  have hr := Real.rpow_nonneg (norm_nonneg (v-w)) K.γ
  dsimp only [sphereKernel,entropyPair]
  rw [after_plus_eq,after_minus_eq]
  change 0 ≤ K.b (angle (v-w) σ) * _ ∧ ENNReal.ofReal (K.b (angle (v-w) σ) * _) = _
  constructor
  · exact mul_nonneg hb (mul_nonneg hr (div_nonneg (logarithm_pair hx hy) (by norm_num)))
  rw [ENNReal.ofReal_mul hb,ENNReal.ofReal_mul hr,jump_real hx hy,
    ENNReal.ofReal_mul hr,eventJump]
  ac_rfl

end P23081.V3

