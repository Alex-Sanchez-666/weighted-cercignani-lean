import RareAdmissible
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {a η δ ρ A B U K e R t : ℝ} {n : ℕ} {g : Vel d → ℝ} {u : Vel d}

lemma HotSupply.log_envelope (s : HotSupply g e n K U B η)
    (hr : 0 < ρ) (hb : 0 < B) (he : 0 < η) :
    ∃ J : ℝ, 0 < J ∧ ∀ {R t : ℝ} {u : Vel d}, ‖u‖ = R →
      Balanced d e R 0 (rare ρ η R) t →
      LogEnvelope (trial g u 0 (rare ρ η R) t) R η J := by
  let J := |log (trialMax d K)| + ρ + B + |log U|
  have hJ : 0 < J := by unfold J; positivity
  refine ⟨J,hJ,?_⟩
  intro R t u hu h
  have hp := h.test_pos s.pop u
  refine ⟨hp,hJ,?_,?_⟩
  · intro x
    apply le_trans (Real.log_le_log (hp x) (h.test_max s.pop s.data.bounded u x))
    unfold J
    linarith [le_abs_self (log (trialMax d K)),abs_nonneg (log U)]
  intro x
  have h₁ := Real.log_le_log (mul_pos h.hot (s.pop.strict _)) (h.test_lower s.pop u x).2

  have hg : log (g (x-u)) = log U + -B*(max 1 ‖x-u‖)^η := by
    rw [s.formula,Pi.smul_apply,smul_eq_mul,stretched,log_mul s.upos.ne' (exp_pos _).ne',log_exp]
  rw [log_mul h.hot.ne' (s.pop.strict _).ne',hg,show log (rare ρ η R) = -ρ*R^η from log_exp _] at h₁
  have hR := h.shell
  have hx := norm_nonneg x
  have hi : max 1 ‖x-u‖ ≤ R+‖x‖ := max_le (by linarith)
    (by linarith [norm_sub_le x u])
  have h₂ := Real.rpow_le_rpow (zero_le_one.trans hR) (show R ≤ R+‖x‖ by linarith) he.le
  have h₃ := Real.rpow_le_rpow (by positivity) hi he.le
  have h₄ := Real.one_le_rpow (show 1 ≤ R+‖x‖ by linarith) he.le
  unfold J
  linarith only [h₁,mul_le_mul_of_nonneg_left h₂ hr.le,mul_le_mul_of_nonneg_left h₃ hb.le,
    neg_le_abs (log U),mul_le_mul_of_nonneg_left h₄ (abs_nonneg (log U)),
    mul_nonneg (abs_nonneg (log (trialMax d K))) (zero_le_one.trans h₄)]

lemma Balanced.bg_zero (h : Balanced d e R 0 (rare ρ η R) t)
    (s : HotSupply g e n K U B η) :
    PacketData (background g 0 (rare ρ η R) t) 0 n K := by
  rw [background,zero_smul,add_zero]
  exact (s.cold t h.low h.high).scaled h.cold_pos h.cold_le

end P23081.V3

