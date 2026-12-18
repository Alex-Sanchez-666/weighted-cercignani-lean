import TransverseLimit
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {g : Vel d → ℝ} {b : ℝ → ℝ} {γ : ℝ} {B : Kernel}

lemma perturb_mul (t : ℝ) (g : Vel d → ℝ) :
    perturb (fun x => t*g x) = fun x => t*perturb g x := by
  funext x; exact mul_left_comm _ _ _

lemma Transverse.scale (h : Transverse g) (t : ℝ) :
    Transverse (fun x => t*g x) := by
  intro a b c
  simp only [perturb_mul,mul_assoc t,integral_const_mul,h a b c,mul_zero]

lemma dirForm_mul [NeZero d] (hb : Measurable (uncurry B))
    {F : Phase d → ℝ} (hf : Measurable F) (t : ℝ) :
    dirForm B (fun x => t*F x) = ENNReal.ofReal (t^2) * dirForm B F := by
  rw [dirForm,dirForm,collisions_eq hb (deltaSq_meas (measurable_const.mul hf)),
    collisions_eq hb (deltaSq_meas hf),← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr; intro x
  simp only [integrand,deltaSq,← mul_sub,mul_pow,ENNReal.ofReal_mul (sq_nonneg _)]
  exact mul_left_comm _ _ _

lemma dirForm_change_mul [NeZero d] (hb : Measurable (uncurry B))
    (hg : Measurable g) (t : ℝ) :
    dirForm B (changePair (fun x => t*g x)) = ENNReal.ofReal (t^2) * dirForm B (changePair g) := by
  rw [← dirForm_mul hb (changePair_meas hg)]
  congr 1; ext p
  simp only [changePair,variation,Pi.add_apply,tensor2]; ring

def TransverseBound (d : ℕ) (B : Kernel) :=
  ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {g : Vel d → ℝ}, SqInt g → Transverse g →
    sqCost (perturb g) ≤ C * dirForm B (changePair g)

lemma transverse_counter [NeZero d] (hb : Measurable (uncurry B))
    (h : ¬TransverseBound d B) (n : ℕ) :
    ∃ g : Vel d → ℝ, SqInt g ∧ Transverse g ∧ mass2 (perturb g) = 1 ∧
      dirForm B (changePair g) ≤ stepFee n := by
  unfold TransverseBound at h
  push Not at h
  obtain ⟨f,hf,hu,h₁⟩ := h (stepFee n)⁻¹ (ENNReal.inv_ne_top.mpr (stepFee_pos n).ne')
  have hp := ENNReal.ofReal_pos.mp ((zero_le _).trans_lt (h₁.trans_eq hf.damp.cost))
  let t := (√(mass2 (perturb f)))⁻¹
  have he : t^2 * mass2 (perturb f) = 1 := by
    unfold t; rw [inv_pow,sq_sqrt hp.le,inv_mul_cancel₀ hp.ne']
  refine ⟨_,hf.scale t,hu.scale t,?_,?_⟩
  · rw [perturb_mul,mass2_scale,he]
  have h₂ := mul_le_mul_of_nonneg_left h₁.le (zero_le (stepFee n))
  rw [← mul_assoc,ENNReal.mul_inv_cancel (stepFee_pos n).ne' (by unfold stepFee; finiteness),
    one_mul,hf.damp.cost] at h₂
  rw [dirForm_change_mul hb hf.meas]
  apply (mul_le_mul_of_nonneg_left h₂ (zero_le _)).trans_eq
  rw [mul_left_comm,← ENNReal.ofReal_mul (sq_nonneg _),he,ENNReal.ofReal_one,mul_one]

end P23081.V3

