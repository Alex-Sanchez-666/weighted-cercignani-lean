import ShellLogarithm
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {f g : Vel d → ℝ} {W : ℝ → ℝ} {u x : Vel d} {E R c a ρ e τ t : ℝ}

lemma shell_field (hρ : ρ < 1/2) (hw : Profile W) (hE : 1 ≤ E) (hd : dyad W E)
    (hc : 0 < c) (hR : 2 ≤ R)
    (ht : 1 + margin ρ * R^2 ≤ -ρ*R^2 + log c + (R-1)^2/2)
    (ha : exp (-ρ * R^2) ≤ a) (hu : ‖u‖ = R) (hx : ‖x-u‖ ≤ 1) (hf : a*c ≤ f x) :
    c * margin ρ / E * (a * R^2 * W R) ≤ W ‖x‖ * maxwell x * phi (f x / maxwell x) := by
  have hp := (exp_pos _).trans_le ha
  have hv := norm_le_norm_sub_add u x
  rw [norm_sub_rev] at hv
  have hh : 1 ≤ ‖x‖ := by linarith
  have he := zero_lt_one.trans_le hE
  have hs := shell_log hc hR ht ha hu hx hf
  have ht' := margin_pos hρ
  have hb := (mul_pos hp hc).trans_le hf
  have hm := maxwell_pos x
  have h₁ : a*c * (margin ρ * R^2) ≤ maxwell x * phi (f x / maxwell x) := by
    rw [phi,mul_add,mul_sub,← mul_assoc (maxwell x) (f x / maxwell x),mul_div_cancel₀ _ hm.ne']
    unfold logRatio at hs
    have hi := mul_le_mul_of_nonneg_left hs hb.le
    have hj := mul_le_mul_of_nonneg_right hf (show 0 ≤ margin ρ * R^2 by positivity)
    linarith
  have hr : 1 ≤ R := by linarith
  have h₂ : W R/E ≤ W ‖x‖ := by
    rw [div_le_iff₀ he,mul_comm]
    exact hd _ _ hr hh (by linarith) (by linarith [norm_le_norm_sub_add x u])
  rw [mul_assoc (W _)]
  have hw' := hw.pos _ hh
  apply le_trans _ (mul_le_mul h₂ h₁ (by positivity) hw'.le)
  exact le_of_eq (by ring)

theorem Population.shell_entropy (h : Population g e) (hw : Profile W) (hρ : ρ < 1/2) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ R : ℝ in atTop, ∀ {u : Vel d} {τ a t : ℝ},
      ‖u‖ = R → Balanced d e R τ a t → exp (-ρ*R^2) ≤ a →
      ENNReal.ofReal (b * (a * R^2 * W R)) ≤ entropy W (trial g u τ a t) := by
  obtain ⟨c,hc,hg⟩ := h.local_floor
  obtain ⟨E,hE,hd⟩ := hw.comp
  have hm := margin_pos hρ
  have he := zero_lt_one.trans_le hE
  have hv := ballVol_pos d zero_lt_one
  refine ⟨ballVol d 1 * (c*margin ρ/E),by positivity,?_⟩
  filter_upwards [shell_start hρ c] with R hr
  intro u τ a t hu hb ha
  rw [mul_assoc,ENNReal.ofReal_mul hv.le,ballVol_ofReal,← volBall_center u,
    mul_comm (volume _),← setLIntegral_const]
  refine le_trans (setLIntegral_mono' measurableSet_closedBall ?_)
    (setLIntegral_le_lintegral _ _)
  intro x hx
  rw [Metric.mem_closedBall,dist_eq_norm] at hx
  exact ENNReal.ofReal_le_ofReal (shell_field hρ hw hE hd hc hr.1 hr.2 ha hu hx
    ((mul_le_mul_of_nonneg_left (hg _ hx) hb.hot.le).trans (hb.test_lower h u x).2))

end P23081.V3

