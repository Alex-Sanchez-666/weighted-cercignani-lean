import HeatCap
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}
variable {R a t x y z : ℝ}

lemma heat_exp (_hx : 0 ≤ x) (hh : z^2 + y^2 ≤ 3*x) :
    (1+x)*exp (-x/2) ≤ 4 * (exp (-(1/12)*z^2)*exp (-(1/12)*y^2)) := by
  apply le_trans (mul_le_mul_of_nonneg_right
    (show 1+x ≤ 4*exp (x/4) by linarith [Real.add_one_le_exp (x/4)]) (exp_pos _).le)
  rw [mul_assoc,← exp_add,← exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)

lemma heat_distance (hr : 1 ≤ R) (p : Phase d) :
    ‖R⁻¹ • (p.1-p.2)‖^2 + ‖p.2‖^2 ≤ 3*((R⁻¹*‖p.1‖)^2 + ‖p.2‖^2) := by
  have hp := inv_pos.mpr (zero_lt_one.trans_le hr)
  have hh : ‖R⁻¹ • (p.1-p.2)‖ ≤ R⁻¹*‖p.1‖ + ‖p.2‖ := by
    rw [norm_smul,Real.norm_of_nonneg hp.le]
    apply le_trans (mul_le_mul_of_nonneg_left (norm_sub_le _ _) hp.le)
    rw [mul_add]
    exact add_le_add le_rfl (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hr))
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) hh 2,sq_nonneg (R⁻¹*‖p.1‖-‖p.2‖),
    sq_nonneg (R⁻¹*‖p.1‖)]

lemma heat_maxwell (x : Vel d) : maxwell x ≤ exp (-‖x‖^2/2) := by
  apply mul_le_of_le_one_left (exp_pos _).le
  simpa [maxwell] using (maxwell_one (0 : Vel d))

lemma TwoHeat.densities (h : TwoHeat a R t) (p : Phase d) :
    tensor2 (cool R⁻¹) (cool t) p ≤
      (R⁻¹)^d * 2^d * exp (-((R⁻¹*‖p.1‖)^2 + ‖p.2‖^2)/2) := by
  have hp := inv_pos.mpr h.warm
  have hi : cool R⁻¹ p.1 ≤ (R⁻¹)^d * exp (-(R⁻¹*‖p.1‖)^2/2) := by
    have hh := heat_maxwell (R⁻¹ • p.1)
    rw [norm_smul,Real.norm_of_nonneg hp.le] at hh
    exact mul_le_mul_of_nonneg_left hh (by positivity)
  have hj : cool t p.2 ≤ 2^d * exp (-‖p.2‖^2/2) :=
    (cool_upper h.cold.1 _).trans (mul_le_mul (pow_le_pow_left₀ h.positive.le h.cold.2 _)
      (heat_maxwell _) (maxwell_pos _).le (by positivity))
  apply le_trans (mul_le_mul hi hj (cool_pos h.positive _).le (by positivity))
  rw [mul_mul_mul_comm,← exp_add]
  exact le_of_eq (by ring_nf)
end P23081.V3

