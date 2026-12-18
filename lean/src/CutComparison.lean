import CountGap
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {b : ℝ → ℝ} {α : ℝ}

theorem Angular.cumulative (ha : Angular d b) (hα : α < 2)
    (hh : ∀ᶠ s in atTop, countB (beta d b) (2*s) ≤ 2^α * countB (beta d b) s) :
    Comparable (H (beta d b)) (countB (beta d b)) ∧
    Comparable (J (beta d b)) (sumB (beta d b)) := by
  let A := (2:ℝ)^α
  have hA : 0 < A := by unfold A; positivity
  have hA' : A < 4 := by
    have hi := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ) < 2) hα
    norm_num [A] at hi ⊢; exact hi
  let C := 4*A/(4-A)
  have hC : 0 < C := div_pos (by positivity) (by linarith)
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
  obtain ⟨r,hr⟩ := eventually_atTop.mp hh
  have hu : ∀ᶠ s in atTop, H (beta d b) s ≤ C * countB (beta d b) s := by
    filter_upwards [eventually_ge_atTop r,eventually_gt_atTop (0:ℝ)] with s hs he
    exact ha.cut_bound hA hA' he (fun x hx => hr _ (hs.trans hx))
  refine ⟨⟨⟨C,hC,hu⟩,1,zero_lt_one,Eventually.of_forall fun s => by
    simpa using (ha.cut_low s).1⟩,⟨C*A/log 2+2,by positivity,?_⟩,1,zero_lt_one,
      Eventually.of_forall fun s => by simpa using (ha.cut_low s).2⟩
  filter_upwards [hu,eventually_ge_atTop (2*r),eventually_gt_atTop (0:ℝ)] with s h₁ hs he
  have h₂ := hr (s/2) (by linarith)
  have h₃ := ha.cut_amplify (s/2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at h₂ h₃
  refine (ha.cut_upper he.le).trans ?_
  rw [add_mul]
  apply add_le_add _ le_rfl
  refine (h₁.trans (mul_le_mul_of_nonneg_left h₂ hC.le)).trans ?_
  conv_rhs => rw [div_mul_eq_mul_div]
  rw [le_div_iff₀ hl]
  change C * (A * countB (beta d b) (s/2)) * log 2 ≤ _
  linarith only [mul_le_mul_of_nonneg_left h₃ (mul_pos hC hA).le]

end P23081.V3

