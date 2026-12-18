import LogShift
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {p q a b c : ℝ}

lemma exchange_log (h : q < p) (a b : ℝ) (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop, powLog q a x ≤ c * powLog p b x := by
  have ho := (isLittleO_log_rpow_rpow_atTop (a-b) (sub_pos.mpr h)).bound hc
  filter_upwards [ho,eventually_gt_atTop (1:ℝ)] with x hh hx
  have hp := zero_lt_one.trans hx
  have ht := log_pos hx
  rw [Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos ht _),
    Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos hp _),
    Real.rpow_sub ht,Real.rpow_sub hp,← mul_div_assoc,
    div_le_div_iff₀ (by positivity) (by positivity)] at hh
  unfold powLog; linarith only [hh]

theorem powLog_order (q a p b : ℝ) :
    Below (powLog q a) (powLog p b) ↔ q < p ∨ q = p ∧ a ≤ b := by
  constructor
  · rintro ⟨C,hc,he⟩
    rcases lt_trichotomy q p with h|h|h
    · exact Or.inl h
    · subst p
      refine Or.inr ⟨rfl,?_⟩
      by_contra! ha
      have ht := (tendsto_rpow_atTop (sub_pos.mpr ha)).comp tendsto_log_atTop
      obtain ⟨x,hx,h₁,h₂⟩ := (he.and ((eventually_gt_atTop (1:ℝ)).and
        (ht.eventually (eventually_gt_atTop C)))).exists
      have hp := zero_lt_one.trans h₁
      have hu := log_pos h₁
      change C < (log x)^(a-b) at h₂
      rw [Real.rpow_sub hu,lt_div_iff₀ (by positivity)] at h₂
      unfold powLog at hx
      linarith [mul_lt_mul_of_pos_left h₂ (Real.rpow_pos_of_pos hp q)]
    obtain ⟨x,hx,hy,hz⟩ := (he.and ((exchange_log h b a
      (show 0 < (2*C)⁻¹ by positivity)).and (eventually_gt_atTop (1:ℝ)))).exists
    have hp := zero_lt_one.trans hz
    have ht := log_pos hz
    have hn : 0 < powLog q a x := by unfold powLog; positivity
    have hu := hx.trans (mul_le_mul_of_nonneg_left hy hc.le)
    rw [← mul_assoc,show C * (2*C)⁻¹ = 1/2 by field_simp] at hu
    linarith
  rintro (h|⟨rfl,h⟩)
  · exact ⟨1,zero_lt_one,exchange_log h _ _ zero_lt_one⟩
  refine ⟨1,zero_lt_one,?_⟩
  filter_upwards [eventually_ge_atTop (exp 1)] with x hx
  have ht : 1 ≤ log x := by simpa using log_le_log (exp_pos 1) hx
  rw [one_mul,powLog,powLog]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht h)
    (Real.rpow_nonneg ((exp_pos 1).le.trans hx) _)

end P23081.V3

