import IsotropicNull
import CutoffReduction
import AngularDomination
open MeasureTheory Real Set Filter
namespace P23081
variable {g : R3 → ℝ} {x y : R3}

open scoped NNReal
variable {K : Kernel} {ν : ℝ}

theorem modeIncrement (a : Coeff) (z : Phase) : inc (mode a) z = 0 := by
  have he : ‖z.1.1+jump z‖^2+‖z.1.2-jump z‖^2 = ‖z.1.1‖^2+‖z.1.2‖^2 :=
    elastic_energy _ _ _ _
  simp only [inc,mode,inner_add_right,inner_sub_right]
  linarith only [congrArg (fun t => a.2.2*t) he]

theorem formSubtractMode (K : Kernel) (g : R3 → ℝ) (a : Coeff) :
    quadraticForm K (g-mode a) = quadraticForm K g := by
  have hi (z : Phase) : inc (g-mode a) z = inc g z := by
    have hh := modeIncrement a z
    simp only [inc,Pi.sub_apply] at hh ⊢
    linarith
  simp only [quadraticForm,hi]

theorem modeFormZero (K : Kernel) (a : Coeff) : quadraticForm K (mode a) = 0 := by
  simp [quadraticForm,modeIncrement]

theorem GrazingRegime.toIsotropic (hk : GrazingRegime K ν) :
    ∃ b : ℝ, 0 < b ∧ ∀ t ∈ Ioc 0 (π/2), b*folded (isotropicKernel K).b t ≤ folded K.b t := by
  obtain ⟨c,hc,hl⟩ := hk.lower
  refine ⟨c*(π/2)^(-1-ν),by positivity,?_⟩
  intro t ht
  have he : folded (isotropicKernel K).b t ≤ 1 := by
    change (1/4+1/4)*sin t ≤ 1
    linarith [sin_le_one t]
  exact (mul_le_of_le_one_right (by positivity) he).trans
    ((mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos ht.1 ht.2
      (by linarith [hk.positive] : -1-ν ≤ 0)) hc.le).trans (hl t ht))

theorem regimeNull (hk : CutoffRegime K ∨ ∃ ν, GrazingRegime K ν)
    {C : ℝ≥0} (hl : LipschitzWith C g) :
    quadraticForm K g = 0 ↔ ∃ a : Coeff, g = mode a := by
  constructor
  · intro he
    apply isotropicNullForm K hl
    apply le_antisymm _ (formNonneg _ _)
    rcases hk with h|⟨ν,h⟩
    · obtain ⟨b,hb,ho⟩ := cutoffOverlap h
      have hi := isotropicForm hb ho hl
      rw [he,mul_zero] at hi
      exact nonpos_of_mul_nonpos_right hi hb
    obtain ⟨b,hb,ha⟩ := h.toIsotropic
    have hi := angularDomination (K := K) (J := isotropicKernel K) rfl ha hl
    rw [he] at hi
    exact nonpos_of_mul_nonpos_right hi hb
  rintro ⟨a,rfl⟩
  exact modeFormZero K a
end P23081
