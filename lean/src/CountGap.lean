import SubquadraticLaw
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {b : ℝ → ℝ} {A s s₀ : ℝ}

def cutGap (μ : Measure ℝ) (C s : ℝ) := (H μ s - C * countB μ s) / s^2

lemma Angular.cut_gap (ha : Angular d b) (hA : 0 < A) (hA' : A < 4) (hs : 0 < s)
    (hh : countB (beta d b) (2*s) ≤ A * countB (beta d b) s) :
    cutGap (beta d b) (4*A/(4-A)) s ≤ cutGap (beta d b) (4*A/(4-A)) (2*s) := by
  let C := 4*A/(4-A)
  have hp : 0 < 4-A := by linarith
  have hi : (4+C)*A = 4*C := by unfold C; field_simp; ring
  have hx := mul_le_mul_of_nonneg_left hh (show 0 ≤ 4+C by unfold C; positivity)
  rw [← mul_assoc (4+C)] at hx
  rw [hi] at hx
  unfold cutGap
  rw [div_le_div_iff₀ (by positivity) (by positivity),mul_pow,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  unfold C at hx
  linarith only [hx,ha.cut_double hs.le]

lemma Angular.cut_bound (ha : Angular d b) (hA : 0 < A) (hA' : A < 4) (hs : 0 < s)
    (hh : ∀ u, s ≤ u → countB (beta d b) (2*u) ≤ A * countB (beta d b) u) :
    H (beta d b) s ≤ 4*A/(4-A) * countB (beta d b) s := by
  let C := 4*A/(4-A)
  let r := fun n : ℕ => (2:ℝ)^n*s
  have hp : 0 < C := div_pos (by positivity) (by linarith)
  have hl (n : ℕ) : s ≤ r n :=
    le_mul_of_one_le_left hs.le (one_le_pow₀ (by norm_num))
  have hmono : Monotone (fun n => cutGap (beta d b) C (r n)) := by
    apply monotone_nat_of_le_succ
    intro n
    rw [show r (n+1) = 2*r n by unfold r; rw [pow_succ']; ring]
    exact ha.cut_gap hA hA' (hs.trans_le (hl n)) (hh _ (hl n))
  have ht : Tendsto r atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).atTop_mul_const hs
  have hz : cutGap (beta d b) C s ≤ 0 := by
    apply ge_of_tendsto (ha.vanish_count.comp ht)
    filter_upwards with n
    rw [comp_apply]
    have h₁ := hmono (Nat.zero_le n)
    dsimp only at h₁
    rw [show r 0 = s by simp [r]] at h₁
    refine h₁.trans (div_le_div_of_nonneg_right (sub_le_self _ ?_) (sq_nonneg _))
    exact mul_nonneg hp.le (integral_nonneg fun _ => countStep_nn _)
  rw [cutGap,div_le_iff₀ (by positivity),zero_mul] at hz
  exact sub_nonpos.mp hz

end P23081.V3

