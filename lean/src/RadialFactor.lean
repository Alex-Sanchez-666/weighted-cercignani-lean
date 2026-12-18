import SeparatedBand
import KernelOrder
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}
structure RadialFactor (d : ℕ) (γ : ℝ) (Λ : ℝ → ℝ) : Prop where
  meas : Measurable Λ
  pos : ∀ r, 0 < r → 0 < Λ r
  local_floor : ∀ δ R : ℝ, 0 < δ → δ ≤ R → ∃ c : ℝ, 0 < c ∧ ∀ r ∈ Icc δ R, c ≤ Λ r
  large : RayCmp Λ (power γ)
  finite : IntegrableOn (fun r => Λ r * r^(d-1)) (Ioo 0 1)

def factored (Λ b : ℝ → ℝ) : Kernel :=
  fun r θ => if θ ≤ π/2 then Λ r * b θ else 0

def factorRatio (Λ : ℝ → ℝ) (γ r : ℝ) := Λ r / r^γ
def lowerRatio (Λ : ℝ → ℝ) (γ C r : ℝ) := min 1 (C * factorRatio Λ γ r)
def scaleAngles (b m : ℝ → ℝ) : Kernel := fun r θ => m r * b θ

variable {Λ b : ℝ → ℝ} {γ C r : ℝ}

lemma RadialFactor.factor_meas (h : RadialFactor d γ Λ) (hb : Measurable b) :
    Measurable (uncurry (factored Λ b)) :=
  Measurable.ite (measurableSet_le measurable_snd measurable_const)
    ((h.meas.comp measurable_fst).mul (hb.comp measurable_snd)) measurable_const

lemma RadialFactor.ratio_meas (h : RadialFactor d γ Λ) : Measurable (factorRatio Λ γ) :=
  h.meas.div (measurable_id.pow_const _)

lemma RadialFactor.ratio_pos (h : RadialFactor d γ Λ) (hr : 0 < r) :
    0 < factorRatio Λ γ r := div_pos (h.pos r hr) (by positivity)

lemma RadialFactor.ratio_floor (h : RadialFactor d γ Λ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ m : ℝ, 0 < m ∧ ∀ x, δ ≤ x → m ≤ factorRatio Λ γ x := by
  obtain ⟨C,hC,hc⟩ := h.large.2
  obtain ⟨c,hp,hj⟩ := h.local_floor δ (max 1 δ) hδ (le_max_right _ _)
  let M := max 1 (δ^γ)
  have hm : 0 < M := by unfold M; positivity
  refine ⟨min C⁻¹ (c/M),by positivity,?_⟩
  intro x hx
  have hr := hδ.trans_le hx
  rw [factorRatio,le_div_iff₀ (by positivity)]
  rcases le_total 1 x with ha|ha
  · apply le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))
    rw [inv_mul_le_iff₀ hC]; exact hc x ha
  have hl : x^γ ≤ M := by
    rcases le_total 0 γ with hg|hg
    · exact le_max_of_le_left (Real.rpow_le_one hr.le ha hg)
    exact le_max_of_le_right (Real.rpow_le_rpow_of_nonpos hδ hx hg)
  apply le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity))
  exact (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ c/M)).trans
    (by rw [div_mul_cancel₀ _ hm.ne']; exact hj _ ⟨hx,ha.trans (le_max_left _ _)⟩)
end P23081.V3

