import RootBase
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {H₀ : ℝ} {f : Vel d → ℝ}
def overlap (g : Vel d → ℝ≥0∞) (h : Vel d) := ∫⁻ x, g (x+h) * g x

theorem overlap_total {g : Vel d → ℝ≥0∞} (h : Measurable g) :
    (∫⁻ y, overlap g y) = (∫⁻ x, g x) ^ 2 := by
  unfold overlap
  rw [lintegral_lintegral_swap (by unfold uncurry; fun_prop)]
  rw [sq,← lintegral_const_mul _ h]
  apply lintegral_congr; intro x
  dsimp only
  rw [lintegral_mul_const _ (show Measurable (fun y => g (x+y)) by fun_prop),
    lintegral_add_left_eq_self]

lemma overlap_bottom (h : Gas H₀ f) :
    ENNReal.ofReal (1/4) ≤ ∫⁻ y, overlap (basePart f H₀) y := by
  rw [overlap_total (g:=basePart f H₀) (coreFn_meas _ (trimmed_meas h.meas _)),sq]
  refine le_trans ?_ (mul_le_mul h.base_mass h.base_mass (zero_le _) (zero_le _))
  rw [← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 1/2)]
  norm_num

lemma overlap_bound (h : Gas H₀ f) (y : Vel d) :
    overlap (basePart f H₀) y ≤ ENNReal.ofReal (exp (1+4*H₀)) *
      ENNReal.ofReal (corr (root f) y) := by
  rw [corr,pair2,ofReal_integral_eq_lintegral_ofReal
    ((h.root_sq.slide y).prod_int h.root_sq)
    (Eventually.of_forall fun _ => mul_nonneg (root_pos _ _) (root_pos _ _)),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

  apply lintegral_mono; intro x
  refine (mul_le_mul (base_point H₀ f (x+y)) (base_point H₀ f x)
    (zero_le _) (zero_le _)).trans ?_
  simp only [slide,ENNReal.ofReal_mul (root_pos _ _)]
  rw [mul_mul_mul_comm,← ENNReal.ofReal_mul (sqrt_nonneg _),← sq,sq_sqrt (exp_pos _).le]

lemma overlap_far {y : Vel d} (hy : 2*bath d < ‖y‖) :
    overlap (basePart f H₀) y = 0 := by
  have he (x : Vel d) : basePart f H₀ (x+y) * basePart f H₀ x = 0 := by
    by_cases hx : ‖x‖ ≤ bath d
    · have hh : ¬‖x+y‖ ≤ bath d := by
        have hi := norm_sub_le (x+y) x
        rw [add_sub_cancel_left] at hi
        linarith
      simp [basePart,coreFn,hh]
    · simp [basePart,coreFn,hx]
  simp [overlap,he]

end P23081.V3

