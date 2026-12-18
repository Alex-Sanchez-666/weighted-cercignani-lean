import StabilityCriterion
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {P : ℝ → ℝ}

lemma Profile.floor_bound (h : Profile P) :
    ∃ N : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ C*(max 1 x)^N * P (max 1 x) := by
  obtain ⟨N,hN⟩ := h.polynomial
  have hp := h.pos 1 le_rfl
  refine ⟨N,(2:ℝ)^N / P 1,by positivity,fun x => ?_⟩
  have hx : 1 ≤ max 1 x := le_max_left _ _
  have hh := hN 1 _ le_rfl hx
  rw [div_one,max_eq_right ((div_le_self zero_le_one hx).trans hx),mul_pow] at hh
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,one_le_div hp]
  exact hh

lemma bell_power_bound (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : Vel d, (max 1 ‖x‖)^n * bell x^2 ≤ C := by
  obtain ⟨C,hC,hc⟩ := exponential_power (by norm_num : (0:ℝ)<1/4) (by norm_num : (0:ℝ)<2) n
  refine ⟨max 1 C,lt_max_of_lt_left zero_lt_one,fun x => ?_⟩
  rcases le_total ‖x‖ 1 with h|h
  · rw [max_eq_left h,one_pow,one_mul]
    exact (pow_le_one₀ (bell_pos _).le (bell_one _)).trans (le_max_left _ _)
  have he := hc _ h
  rw [Real.rpow_two] at he
  rw [max_eq_right h]
  apply le_trans (mul_le_mul he (bell_decay x) (sq_nonneg _) (by positivity))
  rw [mul_assoc,← Real.exp_add,neg_mul,add_neg_cancel,Real.exp_zero,mul_one]
  exact le_max_right _ _

lemma Profile.bell_floor (h : Profile P) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : Vel d, ‖x‖^2 * bell x^2 ≤ C * P (max 1 ‖x‖) := by
  obtain ⟨N,A,hA,ha⟩ := h.floor_bound
  obtain ⟨C,hC,hc⟩ := bell_power_bound (d:=d) (2+N)
  refine ⟨A*C,by positivity,fun x => ?_⟩
  have hh := mul_le_mul_of_nonneg_left (ha ‖x‖) (by positivity : 0 ≤ ‖x‖^2 * bell x^2)
  rw [mul_one] at hh
  apply hh.trans
  calc
    _ = A * (‖x‖^2*(max 1 ‖x‖)^N * bell x^2) * P (max 1 ‖x‖) := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (h.pos _ (le_max_left _ _)).le
      apply mul_le_mul_of_nonneg_left _ hA.le
      refine le_trans ?_ (hc x)
      rw [pow_add]
      gcongr
      exact le_max_right _ _

theorem Profile.core {X : Regime d} (h : Profile P) (hb : WeightedBound X P) :
    CoreBound X := by
  obtain ⟨A,hA,ha⟩ := hb
  obtain ⟨C,hC,hc⟩ := h.bell_floor (d:=d)
  refine ⟨ENNReal.ofReal C*A,by finiteness,fun {B f} hf => ?_⟩
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (ha hf) (zero_le _))
  rw [normCost,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono; intro x
  dsimp only [liftE,localRoot,weighted,wt,devSq]
  rw [mul_pow,mul_pow,← mul_assoc, ENNReal.ofReal_mul (by positivity : 0 ≤ ‖x‖^2 * bell x^2),
    ← mul_assoc, ← ENNReal.ofReal_mul hC.le]
  exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (hc x)) (zero_le _)

end P23081.V3

