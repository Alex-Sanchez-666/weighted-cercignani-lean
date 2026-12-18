import RatioBilling
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {f g : Vel d → ℝ} {v : Vel d} {R A : ℝ} {D : ℝ → ℝ}

lemma distant_pos (hg : ∀ v, 0 ≤ g v) (R : ℝ) (v : Vel d) : 0 ≤ distant g R v :=
  indicator_nonneg (fun x _ => hg x) _

lemma RatioBound.phi_split (h : RatioBound f g R A D)
    (hD : ∀ s, 1 ≤ s → 1 ≤ D s) (hA : 2 ≤ A)
    (hf : ∀ v, 0 ≤ f v) (hg : ∀ v, 0 ≤ g v) (v : Vel d) :
    maxwell v * phi (f v / maxwell v) ≤
      4 * coreFee d A R * D (max 1 ‖v‖) * (deviation f v)^2 +
      coreFee d A R * (max 1 ‖v‖)^2 * (distant g R v * f v) + f v * logFee A (f v) := by
  have hv := core_large d hA R
  have h₁ : 0 ≤ coreFee d A R := by linarith
  have h₂ := hD _ (le_max_left 1 ‖v‖)
  have h₃ : 0 ≤ D (max 1 ‖v‖) := zero_le_one.trans h₂
  have hx := hf v
  have hz := distant_pos hg R v
  have hu := logFee_pos hA (f v)

  rcases le_or_gt (f v / maxwell v) 4 with hm|hm
  · apply (moderate_mx (maxwell_pos v) hx hm).trans
    apply le_add_of_le_of_nonneg _ (by positivity)
    apply le_add_of_le_of_nonneg _ (by positivity)
    exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg (deviation f v))
  obtain ⟨h₄,h₅⟩ := high_mx (maxwell_pos v) hx hm
  have hp := (lt_div_iff₀ (maxwell_pos v)).mp hm
  have hx' := (mul_pos (by norm_num : (0:ℝ) < 4) (maxwell_pos v)).trans hp
  refine h₄.trans ((mul_le_mul_of_nonneg_left (h v hx') hx).trans ?_)
  rw [mul_add,mul_add]
  refine add_le_add (add_le_add ?_ (le_of_eq (by ring))) le_rfl
  apply le_trans (mul_le_mul_of_nonneg_right h₅ (by positivity))
  unfold deviation
  exact le_of_eq (by ring)

end P23081.V3

