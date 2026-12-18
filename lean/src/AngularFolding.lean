import AngleExceptions
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {b : ℝ → ℝ}

lemma fold_pointwise (hp : ∀ θ ∈ Ioc (0:ℝ) π, 0 ≤ b θ)
    {u σ : R3} (ht : angle u σ ∈ Ioo 0 π) (he : angle u σ ≠ π/2) (γ : ℝ) :
    ENNReal.ofReal (‖u‖^γ * b (angle u σ)) + ENNReal.ofReal (‖u‖^γ * b (angle u (-σ))) =
      ENNReal.ofReal (product γ (foldDensity b) ‖u‖ (angle u σ)) +
      ENNReal.ofReal (product γ (foldDensity b) ‖u‖ (angle u (-σ))) := by
  have h₁ := hp _ ⟨ht.1,ht.2.le⟩
  have h₂ := hp (π-angle u σ) ⟨by linarith [ht.2],by linarith [ht.1]⟩
  rw [angle_antipodal,← ENNReal.ofReal_add (by positivity) (by positivity),
    ← mul_add,product,product]
  rcases lt_or_gt_of_ne he with h|h
  · rw [if_pos h.le,if_neg (by linarith),ENNReal.ofReal_zero,add_zero,foldDensity]
  rw [if_neg h.not_ge,if_pos (by linarith),ENNReal.ofReal_zero,zero_add,
    foldDensity,sub_sub_cancel,add_comm (b _)]

lemma fold_angular (hb : Measurable b) (hp : ∀ θ ∈ Ioc (0:ℝ) π, 0 ≤ b θ)
    (γ : ℝ) {u : R3} (hu : u ≠ 0) {F : R3 → ℝ≥0∞} (hf : Measurable F)
    (he : ∀ σ, F (-σ) = F σ) :
    (∫⁻ σ, ENNReal.ofReal (‖u‖^γ * b (angle u σ)) * F σ ∂surface) =
    ∫⁻ σ, ENNReal.ofReal (product γ (foldDensity b) ‖u‖ (angle u σ.val)) * F σ.val ∂surf 3 := by
  have ha : Measurable (angle u) := by unfold angle; fun_prop
  have hg : Measurable (fun σ : R3 => ENNReal.ofReal
      (product γ (foldDensity b) ‖u‖ (angle u σ)) * F σ) := by
    apply Measurable.mul _ hf
    apply Measurable.ennreal_ofReal
    exact Measurable.ite (measurableSet_le ha measurable_const)
      (measurable_const.mul ((fold_density_meas hb).comp ha)) measurable_const
  rw [← sphere_three hg]
  refine surface_symmetrize ((measurable_const.mul (hb.comp ha)).ennreal_ofReal.mul hf) hg ?_
  filter_upwards [almost_interior hu] with σ hs
  simp only [he,← add_mul,fold_pointwise hp hs.1 hs.2]

end P23081.V3

