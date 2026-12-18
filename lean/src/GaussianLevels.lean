import GaussianCross
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {γ t : ℝ} {u v : Vel d} {p : Phase d}

variable {τ a R : ℝ}

lemma translated_budget [NeZero d] (hg : -(d:ℝ) < γ) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ {t R : ℝ} {u v : Vel d},
    1 ≤ t → t ≤ 2 → 1 ≤ R → R ≤ ‖u-v‖ → ‖u-v‖ ≤ 2*R →
      FisherBound γ (translated t u) (translated t v)
        (K * ENNReal.ofReal (power (γ+2) R)) := by
  obtain ⟨C,hC,hc⟩ := gaussian_cross hg
  obtain ⟨E,hE,he⟩ := (power_profile (γ+2)).comp
  refine ⟨C * ENNReal.ofReal E,by finiteness,?_⟩
  intro t R u v ht hu hr h₁ h₂
  apply (hc ht hu u v).mono
  rw [wt,max_eq_right (hr.trans h₁),mul_assoc,
    ← ENNReal.ofReal_mul (zero_le_one.trans hE)]
  exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal
    (he _ _ (hr.trans h₁) hr h₂ (by linarith))) (zero_le _)

lemma trial_gauss (t τ a : ℝ) (u : Vel d) : trial (cool t) u τ a t =
    trio ((1-2*a) • translated t (0:Vel d)) (translated t u) (translated t (-u)) a := by
  have hz : translated t (0:Vel d) = cool t := by funext x; simp [translated,displaced]
  rw [hz,trial,background,← add_smul,portion,show 1-(τ+2*a)+τ = 1-2*a by ring]
  rfl

lemma cold_pop [NeZero d] (ht : 1 ≤ t) :
    Population (cool (d:=d) t) ((d:ℝ)/t^2) := by
  have hp := zero_lt_one.trans_le ht
  refine ⟨cool_stats hp,cool_pos hp,cool_even t,by positivity,?_⟩
  obtain ⟨x,hx,hmin⟩ := (isCompact_closedBall (0:Vel d) 1).exists_isMinOn
    (Metric.nonempty_closedBall.mpr zero_le_one) (cool_cont t).continuousOn
  refine ⟨_,cool_pos hp x,?_⟩
  exact fun y hy => hmin (by simpa [Metric.mem_closedBall] using hy)

lemma opposite_dist (u : Vel d) :
    ‖u - -u‖ = 2 * ‖u‖ := by
  rw [sub_neg_eq_add,← two_smul ℝ u,norm_smul,Real.norm_of_nonneg (by norm_num)]

end P23081.V3

