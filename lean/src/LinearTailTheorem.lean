import LinearProjection
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

def normMW (W : ℝ → ℝ) (g : Vel d → ℝ) :=
  ∫⁻ x, ENNReal.ofReal (maxwell x * W ‖x‖ * (g x)^2)

variable {b W : ℝ → ℝ} {γ ν j : ℝ}

lemma lift_norm (hw : Radial W) (g : Vel d → ℝ) :
    fullCost (gaussLift g) (fun x => ENNReal.ofReal (W x)) = normMW W g := by
  apply lintegral_congr; intro x
  dsimp only [sqWeighted,field2,gaussLift]
  rw [mul_pow,Real.sq_sqrt (maxwell_pos x).le,← ENNReal.ofReal_mul (hw.positive _ (norm_nonneg _)).le,
    ← mul_assoc,mul_comm (W _)]

theorem Angular.spectral (h : Angular 3 b) (hw : Radial W)
    (hb : Below W (A (beta 3 b) γ)) :
    ∃ c : ℝ≥0∞, 0 < c ∧ c ≠ ⊤ ∧ ∀ g : R3 → ℝ, GaussianL2 g →
      (∃! a, Projects g a) ∧ ∀ a, Projects g a →
      c * normMW W (g-mode a) ≤ linearForm (product γ b) g := by
  obtain ⟨K,hK,hk⟩ := h.signed_spectral hw hb
  have ht : 0 < K*4+1 := by positivity
  have hf : K*4+1 ≠ ⊤ := by finiteness
  refine ⟨(K*4+1)⁻¹,ENNReal.inv_pos.mpr hf, ENNReal.inv_ne_top.mpr ht.ne',?_⟩
  intro g hg
  refine ⟨hg.project,?_⟩
  intro a ha
  have hu := hk (hg.residual a) (transverse_residual ha)
  rw [linear_projected,lift_norm hw,← mul_assoc] at hu
  rw [ENNReal.inv_mul_le_iff ht.ne' hf]
  exact hu.trans (mul_le_mul_of_nonneg_right le_self_add (zero_le _))

theorem SharpLaw.linear_tail (h : SharpLaw 3 b ν j) (γ : ℝ) :
    ∃ c : ℝ≥0∞, 0 < c ∧ c ≠ ⊤ ∧ ∀ g : R3 → ℝ, GaussianL2 g →
      (∃! a, Projects g a) ∧ ∀ a, Projects g a →
      c * normMW (logWeight (γ+ν) j) (g-mode a) ≤ linearForm (product γ b) g :=
  h.spectral (logWeight_radial _ _) ((powLog_compare _ _).1.trans (h.value γ).2)

end P23081.V3

