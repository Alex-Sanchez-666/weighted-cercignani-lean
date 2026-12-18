import StandardThree
import PhiFloor
import LogProfile
open MeasureTheory Real
open scoped ENNReal
namespace P23081.Alignment

/- weighted.tex, lines 5 and 28–33. The two finite integrals on the first
   line suffice. In particular we do not assume that f / M is bounded. -/
theorem finiteSplit (w f : R3 → ℝ)
    (hlog : Integrable (fun x => w x * f x * log (f x / M x)))
    (hmass : Integrable (fun x => w x * (f x - M x))) :
    Integrable (fun x => w x * (f x * log (f x / M x) - f x + M x)) ∧
    (∫ x, w x * f x * log (f x / M x)) =
      (∫ x, w x * (f x - M x)) +
      (∫ x, w x * (f x * log (f x / M x) - f x + M x)) := by
  have hs : Integrable (fun x => w x * (f x * log (f x / M x) - f x + M x)) := by
    apply (hlog.sub hmass).congr
    filter_upwards with x
    simp only [Pi.sub_apply]
    ring
  refine ⟨hs, ?_⟩
  rw [← integral_add hmass hs]
  apply integral_congr_ae
  filter_upwards with x
  ring

theorem compensatedForm (f : R3 → ℝ) (x : R3) :
    f x * log (f x / M x) - f x + M x = M x * V3.phi (f x / M x) := by
  unfold V3.phi
  rw [mul_add, mul_sub, ← mul_assoc, mul_div_cancel₀ _ (Mpos x).ne', mul_one]

theorem powerSplit (q : ℝ) (f : R3 → ℝ) (hpos : ∀ᵐ x, 0 ≤ f x)
    (hlog : Integrable (fun x => speed x^q * f x * log (f x / M x)))
    (hmass : Integrable (fun x => speed x^q * (f x - M x))) :
    let E := ∫ x, speed x^q * (f x * log (f x / M x) - f x + M x)
    (∫ x, speed x^q * f x * log (f x / M x)) =
      (∫ x, speed x^q * (f x - M x)) + E ∧
    0 ≤ E ∧ ENNReal.ofReal E = V3.entropy (V3.logWeight q 0) f ∧
      V3.entropy (V3.logWeight q 0) f ≠ ⊤ := by
  intro E
  obtain ⟨hi, he⟩ := finiteSplit (fun x => speed x^q) f hlog hmass
  have hn : 0 ≤ᵐ[volume] fun x => speed x^q * (f x * log (f x / M x) - f x + M x) := by
    filter_upwards [hpos] with x hx
    rw [compensatedForm]
    exact mul_nonneg (Real.rpow_nonneg (speed_pos x).le _) (mul_nonneg (Mpos x).le
      ((sq_nonneg _).trans (V3.phi_sqrt_floor (div_nonneg hx (Mpos x).le))))
  have heq : ENNReal.ofReal E = V3.entropy (V3.logWeight q 0) f := by
    rw [ofReal_integral_eq_lintegral_ofReal hi hn]
    apply lintegral_congr
    intro x
    simp only [V3.logWeight, Real.rpow_zero, mul_one, V3.standard3, compensatedForm,
      speed, mul_assoc]
  exact ⟨he, integral_nonneg_of_ae hn, heq, heq ▸ ENNReal.ofReal_ne_top⟩

#print axioms finiteSplit
#print axioms compensatedForm
#print axioms powerSplit
end P23081.Alignment
