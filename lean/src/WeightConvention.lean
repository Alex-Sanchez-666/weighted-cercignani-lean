import PositiveTime
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {X : Set (Density d)} {B : Kernel} {W P : ℝ → ℝ} {c : ℝ}

lemma Controls.pay_less (h : Controls X B W)
    (hc : 0 < c) (hP : ∀ x, 0 ≤ x → 0 ≤ P x)
    (he : ∀ x, 0 ≤ x → c * P x ≤ W x) : Controls X B P := by
  obtain ⟨k,hk,hk',h⟩ := h
  refine ⟨k * ENNReal.ofReal c,ENNReal.mul_pos hk.ne' (ENNReal.ofReal_pos.mpr hc).ne',
    ENNReal.mul_ne_top hk' ENNReal.ofReal_ne_top,?_⟩
  intro f hf
  rw [mul_assoc]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (zero_le _)) (h f hf)
  unfold entropy
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro x
  dsimp only
  have hp := hP _ (norm_nonneg x)
  have hu := he _ (norm_nonneg x)
  rw [mul_assoc,mul_assoc (W _),ENNReal.ofReal_mul hp,
    ENNReal.ofReal_mul ((mul_nonneg hc.le hp).trans hu),← mul_assoc,
    ← ENNReal.ofReal_mul hc.le]
  exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hu) (zero_le _)

def plusSpeed (q r : ℝ) := (1+r)^q

lemma root_compare {x : ℝ} (hx : 0 ≤ x) :
    √(1+x^2) ≤ 2*(1+x) ∧ 1+x ≤ 2*√(1+x^2) := by
  have hh := Real.sq_sqrt (by positivity : 0 ≤ 1+x^2)
  constructor <;> nlinarith [bracket_ge x,sq_nonneg (x-1)]

theorem weight_convention (q : ℝ) :
    Controls X B (bracket q) ↔ Controls X B (plusSpeed q) := by
  have hh : 0 < (2:ℝ)^|q| := by positivity
  constructor
  · intro h
    apply h.pay_less (inv_pos.mpr hh) (fun x hx => by unfold plusSpeed; positivity)
    intro x hx
    rw [inv_mul_le_iff₀ hh,bracket_repr]
    obtain ⟨ha,hb⟩ := root_compare hx
    exact power_close q (show 1 ≤ 1+x by linarith) (bracket_ge _) hb ha
  intro h
  apply h.pay_less (inv_pos.mpr hh) (fun x hx => ((bracket_radial q).positive x hx).le)
  intro x hx
  rw [inv_mul_le_iff₀ hh,bracket_repr]
  obtain ⟨ha,hb⟩ := root_compare hx
  exact power_close q (bracket_ge _) (show 1 ≤ 1+x by linarith) ha hb

end P23081.V3

