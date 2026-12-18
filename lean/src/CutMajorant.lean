import LogRates
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {b P : ℝ → ℝ} {A s : ℝ}

lemma Angular.majorant_bound (ha : Angular d b) (hA : 0 < A) (hA' : A < 4) (hs : 0 < s)
    (hh : ∀ u, s ≤ u → 0 ≤ P u ∧ countB (beta d b) u ≤ P u ∧ P (2*u) ≤ A * P u) :
    H (beta d b) s ≤ 4*A/(4-A) * P s := by
  let C := 4*A/(4-A)
  let r := fun n : ℕ => (2:ℝ)^n*s
  let G := fun u => (H (beta d b) u-C*P u)/u^2
  have hp : 0 < C := div_pos (by positivity) (by linarith)
  have hl (n : ℕ) : s ≤ r n :=
    le_mul_of_one_le_left hs.le (one_le_pow₀ (by norm_num))
  have hstep (t : ℝ) (ht : s ≤ t) : G t ≤ G (2*t) := by
    have hi := hs.trans_le ht
    have hf : 0 < 4-A := by linarith
    have he : (4+C)*A = 4*C := by unfold C; field_simp; ring
    have hx := mul_le_mul_of_nonneg_left (hh t ht).2.2 (show 0 ≤ 4+C by positivity)
    rw [← mul_assoc (4+C),he] at hx
    unfold G
    rw [div_le_div_iff₀ (by positivity) (by positivity),mul_pow,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    linarith only [hx,ha.cut_double hi.le,(hh (2*t) (by linarith)).2.1]
  have hmono : Monotone (fun n => G (r n)) := by
    apply monotone_nat_of_le_succ
    intro n
    rw [show r (n+1) = 2*r n by unfold r; rw [pow_succ']; ring]
    exact hstep _ (hl n)
  have ht : Tendsto r atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).atTop_mul_const hs
  have hz : G s ≤ 0 := by
    apply ge_of_tendsto (ha.vanish_count.comp ht)
    filter_upwards with n
    have h₁ : G s ≤ G (r n) := by simpa only [show r 0 = s by simp [r]] using hmono (Nat.zero_le n)
    exact h₁.trans (div_le_div_of_nonneg_right (sub_le_self _
      (mul_nonneg hp.le (hh _ (hl n)).1)) (sq_nonneg _))
  unfold G at hz
  rw [div_le_iff₀ (by positivity),zero_mul] at hz
  exact sub_nonpos.mp hz

end P23081.V3

