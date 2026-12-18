import GaussianRotation
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {γ t : ℝ} {u v : Vel d} {p : Phase d}

def score (u v : Vel d) (i j : Fin d) (p : Phase d) :=
  ⟪p.1-u,(generator i j p).1⟫+⟪p.2-v,(generator i j p).2⟫

lemma score_bound (u v : Vel d) (p : Phase d) (i j : Fin d) :
    |score u v i j p| ≤ 2*radius p * spread (u,v) p := by
  obtain ⟨h₁,h₂⟩ := generator_bound p i j
  refine (abs_add_le _ _).trans ((add_le_add
    ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left h₁ (norm_nonneg _)))
    ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left h₂ (norm_nonneg _)))).trans ?_)
  unfold spread; dsimp only
  nlinarith [show 0 ≤ radius p from norm_nonneg _]

lemma score_price (ht : 1 ≤ t) (hu : t ≤ 2) (u v : Vel d) (p : Phase d) (i j : Fin d) :
    (-(t^2)*score u v i j p)^2 ≤ radius p ^ 2 * (64 * spread (u,v) p ^ 4) := by
  have hs := spread_one (u,v) p
  have hx : 0 ≤ radius p := norm_nonneg _
  have h : |-(t^2)*score u v i j p| ≤ 4 * (2*radius p * spread (u,v) p^2) := by
    rw [abs_mul,abs_neg,abs_of_nonneg (sq_nonneg t)]
    refine mul_le_mul (by nlinarith) ((score_bound _ _ _ _ _).trans ?_) (abs_nonneg _)
      (by norm_num)
    exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  have hh := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at hh
  exact hh.trans_eq (by ring)

lemma fisher_pay (ht : 1 ≤ t) (hu : t ≤ 2) (u v : Vel d) (p : Phase d) (i j : Fin d) (γ : ℝ) :
    fisherTerm γ (gaussianPair t u v) i j p ≤
      ENNReal.ofReal (power (γ+2) (radius p)) *
      ENNReal.ofReal (packetPay (u,v) 64 (gaussianPair t u v) p) := by
  have hf : 0 < gaussianPair t u v p := ((translated_pos ht u).tensor (translated_pos ht v)).pos _
  have hr : 0 ≤ radius p := norm_nonneg _
  have he : radius p ^ γ * radius p ^ 2 ≤ power (γ+2) (radius p) := by
    rcases hr.eq_or_lt with h|h
    · rw [← h,zero_pow (by norm_num : (2:ℕ) ≠ 0),mul_zero,power]; positivity
    rw [power,Real.rpow_add h,Real.rpow_two]
  rw [fisherTerm,classicalField,gaussian_slope ht,kinetic,
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul
      (show 0 ≤ power _ (radius p) by unfold power; positivity)]
  apply ENNReal.ofReal_le_ofReal
  change radius p^γ * ((-(t^2)*score u v i j p * gaussianPair t u v p)^2 /
    gaussianPair t u v p) ≤ _
  rw [mul_pow (-(t^2)*_),mul_div_assoc,show (gaussianPair t u v p)^2 / gaussianPair t u v p = gaussianPair t u v p by field_simp]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (score_price ht hu u v p i j) hf.le) (by positivity : 0 ≤ radius p^γ)).trans ?_
  rw [mul_assoc (radius p^2),← mul_assoc]
  exact mul_le_mul_of_nonneg_right he (by positivity)

end P23081.V3

