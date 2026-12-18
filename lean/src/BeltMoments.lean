import BeltNormal
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

lemma quadratic_lift (f : Density d) :
    sqCost (liftE (localRoot f)) ≤ normCost f (wt (power 2)) := by
  apply lintegral_mono; intro x
  rw [weighted,devSq,wt,power,rpow_two,← ENNReal.ofReal_mul (sq_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [liftE,localRoot,mul_pow,mul_pow,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  refine (mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (bell_pos x).le (bell_one x))).trans ?_
  gcongr
  exact le_max_right _ _

lemma quadratic_error (f : Density d) :
    errorMass f ≤ 2 * normCost f (wt (power 2)) := by
  unfold normCost
  rw [← lintegral_const_mul' _ _ (by finiteness)]
  apply lintegral_mono; intro x
  dsimp only
  rw [weighted,wt,power,rpow_two,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (zero_le _)
  have hw : weight2 x ≤ 2*(max 1 ‖x‖)^2 := by
    rw [two_mul,weight2]
    exact add_le_add (one_le_pow₀ (le_max_left _ _)) (by gcongr; exact le_max_right _ _)
  simpa [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)] using ENNReal.ofReal_le_ofReal hw

variable {H₀ Γ : ℝ} {g v t : ℕ → ℝ} {u : ℕ → Density d} {J : ℕ → ℝ≥0∞}

lemma belt_tight (a : ∀ n, BeltData H₀ Γ (g n) (v n) (u n) (J n))
    (ht : ∀ n, 0 < t n) (he : ∀ n, baseH (u n) = ENNReal.ofReal (t n ^ 2))
    (hd : ∀ n, J n ≤ baseH (u n)) :
    Tight2 (fun n => normalized (u n) (t n)) := by
  obtain ⟨C,hC,hc⟩ := belt_quadratic (a 0).gas.dim
  apply tight_of_lift (C:=2*C) (by finiteness)
  intro n
  rw [show liftE (normalized (u n) (t n)) = (fun x => (t n)⁻¹ * liftE (localRoot (u n)) x) by
    ext; simp only [liftE,normalized]; ring,sqCost_scale]
  refine (mul_le_mul_of_nonneg_left ((quadratic_lift _).trans (hc (a n))) (zero_le _)).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add (hd n) le_rfl)
    (zero_le C)) (zero_le _)).trans ?_
  rw [he,← two_mul]
  exact (show ENNReal.ofReal ((t n)⁻¹^2) * (C * (2*ENNReal.ofReal (t n^2))) =
    2*C*(ENNReal.ofReal ((t n)⁻¹^2)*ENNReal.ofReal (t n^2)) by ring).trans_le
      (by rw [cancel_normal (ht n),mul_one])


end P23081.V3

