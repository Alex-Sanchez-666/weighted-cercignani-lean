import NearTimes
open MeasureTheory Real Set Filter
open scoped Classical
namespace P23081
variable {s : ℕ} {d t M : ℝ} {p q : TreeField}
variable {x : GasTuple s} {Y : ℝ → GasTuple s} {L : Set (GasTuple s)} {i : Fin s} {w : R3}
variable {h : R3 → ℝ} {T e A B : ℝ} {f : GasField}

variable {v n : R3} {r : ℝ}
variable {ρ η : ℝ} {j : Fin s}

def OffLine (η : ℝ) (q u : R3) := ∀ a : ℝ, η ≤ ‖u - a • q‖

theorem OffLine.speed {q u : R3} (h : OffLine η q u) : η ≤ ‖u‖ := by simpa using h 0

theorem OffLine.clear {q u : R3} {V b : ℝ} (h : OffLine η q u) (hu : ‖u‖ ≤ V)
    (hη : 0 < η) (hb : 0 < b) (hq : ρ ≤ ‖q‖)
    (hs : d*V < (ρ-d)*η) : d < ‖q-b • u‖ := by
  have he : b • (u - b⁻¹ • q) = -(q-b • u) := by
    rw [smul_sub,smul_inv_smul₀ hb.ne',neg_sub]
  have hl := mul_le_mul_of_nonneg_left (h b⁻¹) hb.le
  have he' : b * ‖u - b⁻¹ • q‖ = ‖q-b • u‖ := by
    simpa only [norm_smul,Real.norm_eq_abs,abs_of_pos hb,norm_neg] using congrArg norm he
  rw [he'] at hl
  by_contra! hc
  have hj : ρ ≤ ‖q-b • u‖ + b*V := by
    refine hq.trans ?_
    calc
      _ = ‖q-b • u + b • u‖ := by rw [sub_add_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add le_rfl (by
        rw [norm_smul,Real.norm_eq_abs,abs_of_pos hb]; exact mul_le_mul_of_nonneg_left hu hb.le))
  have hV := (norm_nonneg u).trans hu
  nlinarith [mul_le_mul_of_nonneg_right (show ρ-d ≤ b*V by linarith) hη.le,
    mul_le_mul_of_nonneg_right (hl.trans hc) hV]

theorem impactAway (hn : ‖n‖ = 1) {u : R3}
    (hu : inner ℝ u n < 0) {b : ℝ} (hb : 0 < b) :
    d < ‖d • n - b • u‖ := by
  have hh := (le_abs_self _).trans (abs_real_inner_le_norm (d • n - b • u) n)
  rw [inner_sub_left,real_inner_smul_left,real_inner_smul_left,real_inner_self_eq_norm_sq,hn,
    one_pow,mul_one,mul_one] at hh
  linarith [mul_neg_of_pos_of_neg hb hu]

theorem kickNormal (v w : R3) (hn : ‖n‖ = 1) :
    inner ℝ (v-backwardKick v w n-(w+backwardKick v w n)) n = -|inner ℝ (v-w) n| := by
  unfold backwardKick
  split
  next h =>
    rw [abs_of_pos h]
    simp only [kick,inner_sub_left,inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,hn]
    ring
  next h => simp [abs_of_nonpos (not_lt.mp h)]
end P23081
