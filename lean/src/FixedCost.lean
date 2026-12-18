import FixedDirection
open MeasureTheory Real Set Filter
namespace P23081
variable {g : R3 → ℝ} {x y : R3}

noncomputable def fixedWeight (γ : ℝ) (p : R3 × R3) :=
  M p.1*M p.2*‖p.1-p.2‖^γ/4

noncomputable def fixedJump (L : R3 ≃ₗᵢ[ℝ] R3) (g : R3 → ℝ) (p : R3 × R3) :=
  g (afterPlus (p,L (p.1-p.2)))+g (afterMinus (p,L (p.1-p.2)))-g p.1-g p.2

noncomputable def fixedCost (γ : ℝ) (g : R3 → ℝ) (L : R3 ≃ₗᵢ[ℝ] R3) (p : R3 × R3) :=
  ENNReal.ofReal (fixedWeight γ p)*ENNReal.ofReal (fixedJump L g p ^ 2)

theorem fixedMeas (γ : ℝ) (hg : Measurable g) (L : R3 ≃ₗᵢ[ℝ] R3) :
    Measurable (fixedCost γ g L) := by
  unfold fixedCost fixedWeight fixedJump afterPlus afterMinus M gaussian
  fun_prop

theorem fixedSplit (γ : ℝ) (g : R3 → ℝ) (L : R3 ≃ₗᵢ[ℝ] R3) (c : R3)
    {r : ℝ} (hr : 0 < r) (hx : ‖x‖ = 1) :
    fixedCost γ g L (splitPair c (r • x)) =
      ENNReal.ofReal (thermalFactor γ c r)*dirDiff (sumProfile g c r) x (L x) := by
  have he : ‖r • x‖ = r := by rw [norm_smul,hx,mul_one,Real.norm_of_nonneg hr.le]
  simp only [fixedCost,fixedWeight,fixedJump,splitDiff,splitGaussian,he,map_smul,
    (afterSplit _ _ _).1,(afterSplit _ _ _).2,thermalFactor,dirDiff,sumProfile,sub_add_eq_sub_sub]

noncomputable def fixedForm (γ : ℝ) (g : R3 → ℝ) (L : R3 ≃ₗᵢ[ℝ] R3) :=
  ∫⁻ p, fixedCost γ g L p ∂(volume : Measure R3).prod volume

theorem fixedRadial (γ : ℝ) (hg : Measurable g) (L : R3 ≃ₗᵢ[ℝ] R3) :
    fixedForm γ g L = ∫⁻ c, ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (r^2)*
      (ENNReal.ofReal (thermalFactor γ c r)*(∫⁻ x, dirDiff (sumProfile g c r) x (L x) ∂surface)) := by
  have hm := fixedMeas γ hg L
  rw [fixedForm,relativeVolume hm]
  apply lintegral_congr
  intro c
  rw [sphereRadial (F := fun u => fixedCost γ g L (splitPair c u))
    (hm.comp (by unfold splitPair; fun_prop))]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  apply congrArg (fun v => ENNReal.ofReal (r^2)*v)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact (lintegral_congr_ae (surfaceUnit.mono fun _ hx => fixedSplit γ g L c hr hx))
end P23081
