import InnerBand
import RawCriterion
open MeasureTheory Real Set Filter Topology
open scoped ContDiff
namespace P23081

theorem coreAnn {R : ℝ} {x : R3} (hx : x ∈ coreBand R) : x ∈ ann R := by
  obtain ⟨h,g⟩ := (memBand (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num : (1:ℝ)/4 < 3/4) (R := R) x).mp hx
  exact ⟨by linarith, by linarith⟩

theorem annRatio {R : ℝ} {x y : R3} (hx : x ∈ ann R) (hy : y ∈ ann R) :
    speed x ≤ 2 * speed y := by
  unfold speed
  nlinarith [hx.2,hy.1,norm_nonneg x,norm_nonneg y]

theorem annPower {R : ℝ} {x y : R3} (hx : x ∈ ann R) (hy : y ∈ ann R) (k : ℝ) :
    speed x ^ k ≤ (2:ℝ)^|k| * speed y ^ k := by
  rcases le_total 0 k with h|h
  · rw [abs_of_nonneg h,← Real.mul_rpow (by norm_num) (speed_pos y).le]
    exact Real.rpow_le_rpow (speed_pos x).le (annRatio hx hy) h
  · rw [abs_of_nonpos h,Real.rpow_neg (by norm_num),← div_eq_inv_mul,
      le_div_iff₀ (by positivity),mul_comm,← Real.mul_rpow (by norm_num) (speed_pos x).le]
    exact Real.rpow_le_rpow_of_nonpos (speed_pos y) (annRatio hy hx) h

theorem annM {R : ℝ} {x y : R3} (hx : x ∈ ann R) (hy : y ∈ ann R) :
    M x ≤ exp 1 * M y := by
  unfold M gaussian
  rw [mul_left_comm (exp 1), ← exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Real.exp_le_exp.mpr (by linarith [hx.1,hy.2])

theorem annWeight {R : ℝ} {x y : R3} (hx : x ∈ ann R) (hy : y ∈ ann R) (k : ℝ) :
    M x * speed x ^ k ≤ exp 1 * (2:ℝ)^|k| * (M y * speed y ^ k) := by
  have hp := speed_pos x
  exact (mul_le_mul (annM hx hy) (annPower hx hy k) (by positivity)
    (mul_pos (exp_pos _) (Mpos _)).le).trans_eq (by ring)

theorem plateauSmooth : ContDiff ℝ ∞ (⇑plateau) := plateau.contDiff
end P23081
