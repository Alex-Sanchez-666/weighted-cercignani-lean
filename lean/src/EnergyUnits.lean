import PositiveTime
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

def dilate (d : ℕ) (x : Vel d) := √(d:ℝ) • x

def stateLaw (f : Density d) : Measure (Vel d) := volume.withDensity (dens f)

def lawWeight (μ : Measure (Vel d)) (a η : ℝ) :=
  ∫⁻ v, ENNReal.ofReal (exp (a*‖v‖^η)) ∂μ

variable {a η γ : ℝ} {μ : Measure (Vel d)} {f : Density d}

lemma dilate_norm (x : Vel d) : ‖dilate d x‖ = √(d:ℝ) * ‖x‖ := by
  rw [dilate,norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _)]

theorem dilate_energy (hμ : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂μ) = 1) :
    (∫⁻ v, ENNReal.ofReal (‖v‖^2) ∂μ.map (dilate d)) = (d:ℝ≥0∞) := by
  rw [lintegral_map (by fun_prop) (by unfold dilate; fun_prop)]
  simp only [dilate_norm,mul_pow,Real.sq_sqrt (Nat.cast_nonneg d),
    ENNReal.ofReal_mul (Nat.cast_nonneg d)]
  rw [lintegral_const_mul _ (by fun_prop),hμ,mul_one,ENNReal.ofReal_natCast]

theorem dilate_moment [NeZero d] (hf : Measurable f)
    (he : stateLaw f = μ.map (dilate d)) :
    moment (a/(√(d:ℝ))^η) η f = lawWeight μ a η := by
  have hd : 0 < (d:ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  have hp : 0 < (√(d:ℝ))^η := Real.rpow_pos_of_pos (Real.sqrt_pos.mpr hd) η
  have hl : moment (a/(√(d:ℝ))^η) η f = lawWeight (stateLaw f) (a/(√(d:ℝ))^η) η := by
    unfold lawWeight stateLaw moment
    rw [lintegral_withDensity_eq_lintegral_mul _ (dens_meas hf) (by fun_prop)]
    refine lintegral_congr fun x => ?_
    rw [Pi.mul_apply,dens,ENNReal.ofReal_mul (exp_pos _).le,mul_comm]
  rw [hl,he,lawWeight,lawWeight,lintegral_map (by fun_prop) (by unfold dilate; fun_prop)]
  refine lintegral_congr fun x => ?_
  rw [dilate_norm,Real.mul_rpow (sqrt_nonneg _) (norm_nonneg _),
    ← mul_assoc,div_mul_cancel₀ _ hp.ne']

theorem dilate_product (b : ℝ → ℝ) (x y : Vel d) (γ θ : ℝ) :
    product γ b ‖dilate d x - dilate d y‖ θ =
      (d:ℝ)^(γ/2) * product γ b ‖x-y‖ θ := by
  have ht : (d:ℝ)^(γ/2) = (√(d:ℝ))^γ := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul (Nat.cast_nonneg _)]
    ring_nf
  unfold product dilate
  rw [← smul_sub,ht,norm_smul,Real.norm_of_nonneg (sqrt_nonneg _),
    Real.mul_rpow (sqrt_nonneg _) (norm_nonneg _)]
  split_ifs <;> ring

end P23081.V3

