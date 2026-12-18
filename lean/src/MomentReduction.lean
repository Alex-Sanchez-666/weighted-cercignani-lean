import Relaxation
import WpCriteria
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}
variable {a b η : ℝ} {f : Vel d → ℝ}

lemma moment_decrease (hf : ∀ x, 0 ≤ f x) (η : ℝ) (hab : b ≤ a) :
    moment b η f ≤ moment a η f := by
  apply lintegral_mono
  intro v
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right hab (Real.rpow_nonneg (norm_nonneg _) _))) (hf _))

lemma exp_small_majorant (ha : 0 < a) (hc : a ≤ 1/4) (he : 0 < η) (hu : η ≤ 2)
    (x : Vel d) :
    exp (a * ‖x‖^η) * maxwell x ≤ exp 1 * exp (-(1/4)*‖x‖^2) := by
  have hh : ‖x‖^η ≤ 1 + ‖x‖^2 := by
    rcases le_total ‖x‖ 1 with h|h
    · exact (Real.rpow_le_one (norm_nonneg _) h he.le).trans
        (le_add_of_nonneg_right (sq_nonneg _))
    have hi := Real.rpow_le_rpow_of_exponent_le h hu
    rw [Real.rpow_two] at hi; linarith
  apply le_trans (mul_le_mul_of_nonneg_left (maxwell_upper x) (exp_pos _).le)
  rw [← exp_add,← exp_add,exp_le_exp]
  linarith [mul_le_mul_of_nonneg_left hh ha.le,
    mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ 1+‖x‖^2)]

theorem moment_gauss_small [NeZero d] (ha : 0 < a) (hc : a ≤ 1/4)
    (he : 0 < η) (hu : η ≤ 2) : moment a η (maxwell (d:=d)) ≠ ⊤ := by
  have hi := (gauss_int (d:=d) (by norm_num : (0:ℝ)<1/4)).const_mul (exp 1)
  apply ne_of_lt
  refine lt_of_le_of_lt (b:=∫⁻ x : Vel d, ENNReal.ofReal (exp 1 * exp (-(1/4)*‖x‖^2))) ?_ ?_
  · exact lintegral_mono fun x => ENNReal.ofReal_le_ofReal (exp_small_majorant ha hc he hu x)
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun x => by dsimp only; positivity)]
  exact ENNReal.ofReal_lt_top
end P23081.V3

