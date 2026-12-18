import LogChoice
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

def centerTail (P : ℝ → ℝ) (f : Vel d → ℝ) (R : ℝ) :=
  ∫⁻ v in {v | R < ‖v‖} ∩ overRatio f, wt P ‖v‖ * dens f v

variable {f : Vel d → ℝ} {R γ H₀ : ℝ} {b : Kernel}

lemma center_expr (P : ℝ → ℝ) (hf : Measurable f) (R : ℝ) :
    centerTail P f R = fund P R f (hotLog f) := by
  rw [centerTail,← lintegral_indicator ((tailMeasSet R).inter (high_ratio_meas hf))]
  apply lintegral_congr; intro v
  by_cases h : R < ‖v‖ <;> by_cases hu : v ∈ overRatio f <;> simp [hotSlice,tailFn,hotLog,h,hu]

theorem AngularFamily.log_tail (a : AngularFamily d b) (hA : Profile (rawA d b γ))
    (hK : Profile (rawK d b γ)) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∃ N : ℕ, ∃ R₀ : ℝ, 1 ≤ R₀ ∧ 
    ∀ R : ℝ, R₀ ≤ R → ∀ {H₀ : ℝ} {f : Vel d → ℝ}, Gas H₀ f →
    centerTail (rawK d b γ) f R ≤ D * (diss (coupled γ b) f +
      tailCost f (wt (rawA d b γ)) (R/8) + broadRate d N R * normCost f (wt (rawA d b γ))) := by
  obtain ⟨L,hL⟩ := (eventually_L d).exists
  have hm : thermalCost d ≠ ⊤ := by unfold thermalCost; finiteness
  obtain ⟨D,hD,N,hh⟩ := a.transfer (log_charge d b) hA hK hL smallFactor_pos le_rfl hm
  refine ⟨D,hD,N,max (8*L) (80*exp 1),le_max_of_le_left (by linarith [hL.1]),?_⟩
  intro R hR H₀ f hf
  rw [center_expr _ hf.meas]
  exact hh R (le_trans (le_max_left _ _) hR) hf (thermal_meas hf.meas) (thermal_int hf).le
    (hotLog_choice hf.meas (le_trans (le_max_right _ _) hR)) (log_covered f L)

end P23081.V3

