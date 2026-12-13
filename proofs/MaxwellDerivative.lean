import NonradialStrict
import Mathlib.Analysis.Calculus.ContDiff.Bounds
open MeasureTheory Real Set Filter Topology
open scoped ContDiff
namespace P23081

noncomputable def maxwellSlope : R3 →L[ℝ] R3 →L[ℝ] ℝ := -(innerSL ℝ)

theorem maxwellSmooth : ContDiff ℝ ∞ M := by
  have hi : ContDiff ℝ ∞ (fun x : R3 => ‖x‖^2) := contDiff_id.norm_sq ℝ
  exact contDiff_const.mul ((hi.div_const 2).neg.exp)

theorem maxwellDerivative : fderiv ℝ M = fun x => M x • maxwellSlope x := by
  funext x
  have hn := (hasFDerivAt_id (𝕜 := ℝ) x).norm_sq.const_mul (-(1/2):ℝ)
  have he : HasFDerivAt (fun y : R3 => -(‖y‖^2/2)) (maxwellSlope x) x := by
    convert hn using 1
    · ext y; simp only [id]; ring
    · simp only [id,ContinuousLinearMap.comp_id,maxwellSlope,ContinuousLinearMap.neg_apply]
      ext y
      simp
  have hh := (he.exp.const_mul (√(2/π)/(4*π))).fderiv
  unfold M gaussian
  rw [hh,mul_smul]

theorem slopeDerivBound (n : ℕ) (x : R3) :
    ‖iteratedFDeriv ℝ n maxwellSlope x‖ ≤ ‖maxwellSlope‖*(1+‖x‖) := by
  cases n with
  | zero =>
    rw [norm_iteratedFDeriv_zero]
    exact (maxwellSlope.le_opNorm x).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (norm_nonneg _))
  | succ n =>
    have he : fderiv ℝ maxwellSlope = fun _ => maxwellSlope := funext fun _ => maxwellSlope.fderiv
    rw [← norm_iteratedFDeriv_fderiv,he]
    by_cases hn : n = 0
    · rw [hn,norm_iteratedFDeriv_zero]
      exact le_mul_of_one_le_right (norm_nonneg _) (le_add_of_nonneg_right (norm_nonneg _))
    rw [iteratedFDeriv_const_of_ne hn,Pi.zero_apply,norm_zero]
    positivity

theorem gaussianPowerBound (k : ℕ) (r : ℝ) :
    r^k * exp (-(r^2/2)) ≤ 1+2^k*(k.factorial:ℝ) := by
  have he := Real.pow_div_factorial_le_exp (r^2/2) (by positivity) k
  rw [div_pow,div_div] at he
  have hu : (r^k)^2 ≤ exp (r^2/2)*(2^k*(k.factorial:ℝ)) := by
    rw [← pow_mul,mul_comm k,pow_mul]
    exact (div_le_iff₀ (by positivity : 0 < (2:ℝ)^k*(k.factorial:ℝ))).mp he
  rw [exp_neg,← div_eq_mul_inv]
  apply (div_le_iff₀ (exp_pos _)).mpr
  have hl := one_le_exp_iff.mpr (show 0 ≤ r^2/2 by positivity)
  nlinarith [sq_nonneg (r^k-1)]
end P23081
