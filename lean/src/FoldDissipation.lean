import AngularFolding
import PairCost
import SphereForms
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

def eventJump (f : R3 → ℝ) (v w σ : R3) : ℝ≥0∞ :=
  jump (f v * f w) (f (out v w σ)*f (out v w (-σ)))

def wholeD (γ : ℝ) (b : ℝ → ℝ) (f : R3 → ℝ) : ℝ≥0∞ :=
  (4 : ℝ≥0∞)⁻¹ * ∫⁻ v, ∫⁻ w, ∫⁻ σ,
    ENNReal.ofReal (‖v-w‖^γ * b (angle (v-w) σ)) * eventJump f v w σ ∂surface

variable {b : ℝ → ℝ} {f : R3 → ℝ}

lemma event_jump_meas (hf : Measurable f) (v w : R3) : Measurable (eventJump f v w) := by
  unfold eventJump
  exact jump_meas.comp (measurable_const.prodMk
    ((hf.comp (show Measurable (fun σ => out v w σ) by unfold out; fun_prop)).mul
      (hf.comp (show Measurable (fun σ => out v w (-σ)) by unfold out; fun_prop))))

lemma event_jump_even (f : R3 → ℝ) (v w σ : R3) :
    eventJump f v w (-σ) = eventJump f v w σ := by
  rw [eventJump,eventJump,neg_neg,mul_comm (f (out v w (-σ)))]

theorem diss_folding (hb : Measurable b) (hp : ∀ θ ∈ Ioc (0:ℝ) π, 0 ≤ b θ)
    (γ : ℝ) (hf : Measurable f) :
    wholeD γ b f = diss (product γ (foldDensity b)) f := by
  unfold wholeD diss
  congr 1
  apply lintegral_congr
  intro v
  apply lintegral_congr_ae
  have hne : ∀ᵐ w : R3, w ≠ v := by simp [ae_iff]
  filter_upwards [hne] with w hw
  exact fold_angular hb hp γ (sub_ne_zero.mpr (Ne.symm hw))
    (event_jump_meas hf v w) (event_jump_even f v w)

end P23081.V3

