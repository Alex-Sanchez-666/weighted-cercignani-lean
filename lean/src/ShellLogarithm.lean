import TrialClass
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {f : Vel d → ℝ} {W : ℝ → ℝ} {u x : Vel d} {E R c a ρ : ℝ}

def margin (ρ : ℝ) := (1/2-ρ)/2

lemma margin_pos (hr : ρ < 1/2) : 0 < margin ρ := by unfold margin; linarith

lemma shell_start (hρ : ρ < 1/2) (c : ℝ) :
    ∀ᶠ R : ℝ in atTop, 2 ≤ R ∧ 1 + margin ρ * R^2 ≤ -ρ*R^2 + log c + (R-1)^2/2 := by
  have hp := margin_pos hρ
  filter_upwards [eventually_ge_atTop (2:ℝ),eventually_ge_atTop (2 / margin ρ),
    eventually_ge_atTop (1-log c)] with R hr hl hu
  have h := mul_le_mul_of_nonneg_right ((div_le_iff₀ hp).mp hl) (by linarith : 0 ≤ R)
  unfold margin at *
  exact ⟨hr,by nlinarith⟩

lemma shell_log (hc : 0 < c) (hR : 2 ≤ R)
    (ht : 1 + margin ρ * R^2 ≤ -ρ*R^2 + log c + (R-1)^2/2)
    (ha : exp (-ρ * R^2) ≤ a) (hu : ‖u‖ = R) (hx : ‖x-u‖ ≤ 1) (hf : a*c ≤ f x) :
    1 + margin ρ * R^2 ≤ logRatio f x := by
  have hp := (exp_pos _).trans_le ha
  have he := (mul_pos hp hc).trans_le hf
  have h₁ := log_le_log (mul_pos hp hc) hf
  rw [log_mul hp.ne' hc.ne'] at h₁
  have h₂ := log_le_log (maxwell_pos x) (maxwell_upper x)
  rw [log_exp] at h₂
  have h₃ := log_le_log (exp_pos _) ha
  rw [log_exp] at h₃
  have hw : R-1 ≤ ‖x‖ := by
    have hv := norm_le_norm_sub_add u x
    rw [norm_sub_rev] at hv
    linarith
  rw [logRatio,log_div he.ne' (maxwell_pos _).ne']
  linarith [pow_le_pow_left₀ (by linarith : 0 ≤ R-1) hw 2]

end P23081.V3

