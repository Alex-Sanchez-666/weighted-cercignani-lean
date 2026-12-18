import WpMatches
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {ν p γ η H₀ a M : ℝ} {χ W : ℝ → ℝ}

theorem Window.wp (h : Window d ν p χ) (hg : -(d:ℝ) < γ)
    (hw : Radial W) (h₀ : 0 < H₀) :
    Controls {f : Density d | Gas H₀ f} (coupled γ (windowB d ν p χ)) W ↔
    wpCritical ν p ≤ γ ∧ Below W (windowWeight γ ν p) := by
  obtain ⟨hA,hK⟩ := h.profiles γ
  rw [h.floor.ordinary_iff hg hA hK hw h₀,(h.kinetic γ).test,(h.eval_weight γ).test]
  exact and_congr (by constructor <;> intro <;> linarith) Iff.rfl

theorem Window.strong (h : Window d ν p χ) (hg : -(d:ℝ) < γ) (h₀ : 0 < H₀) :
    Controls {f : Density d | Gas H₀ f} (coupled γ (windowB d ν p χ)) (fun _ => 1) ↔
    wpCritical ν p ≤ γ := by
  obtain ⟨hA,hK⟩ := h.profiles γ
  rw [h.floor.ordinary_iff hg hA hK unit_radial h₀]
  constructor
  · intro hi
    linarith [((h.kinetic γ).test 2).mp hi.1]
  intro hp
  have hi := ((h.kinetic γ).test 2).mpr (by linarith)
  exact ⟨hi,easy_quotient hi⟩

theorem Window.wp_exp (h : Window d ν p χ) (hg : -(d:ℝ) < γ)
    (hw : Radial W) (h₀ : 0 < H₀) (hx : 0 < a) (he : 0 < η) (hu : η ≤ 2)
    (hcap : η = 2 → a < 1/2) (hM : moment a η (maxwell (d:=d)) < ENNReal.ofReal M) :
    Controls {f : Density d | expGas H₀ a η M f} (coupled γ (windowB d ν p χ)) W ↔
      Below W (power (γ-wpIndex ν p η)) := by
  have hQ := h.qprofile γ hu
  rw [h.floor.exponential hg (h.profiles γ).1 hQ hw h₀ hx he hu hcap hM,
    ← single_scale hw hQ,(h.eval_expo γ hu).test]

theorem Window.wp_exp_power (h : Window d ν p χ) (hg : -(d:ℝ) < γ)
    (h₀ : 0 < H₀) (hx : 0 < a) (he : 0 < η) (hu : η ≤ 2)
    (hcap : η = 2 → a < 1/2) (hM : moment a η (maxwell (d:=d)) < ENNReal.ofReal M)
    (q : ℝ) :
    Controls {f : Density d | expGas H₀ a η M f} (coupled γ (windowB d ν p χ)) (bracket q) ↔
      q ≤ γ-wpIndex ν p η := by
  rw [h.wp_exp hg (bracket_radial q) h₀ hx he hu hcap hM,(bracket_power q).back,power_test]

end P23081.V3

