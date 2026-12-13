import MaxwellDerivative
import Mathlib.Analysis.Distribution.SchwartzSpace
open MeasureTheory Real Filter Topology
open scoped ContDiff SchwartzMap
namespace P23081

theorem maxwellBaseDecay (k : ℕ) : ∃ C : ℝ, ∀ x, ‖x‖^k * ‖M x‖ ≤ C := by
  let c := √(2/π)/(4*π)
  refine ⟨c*(1+2^k*(k.factorial:ℝ)),fun x => ?_⟩
  rw [Real.norm_of_nonneg (Mpos x).le,M,gaussian,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (gaussianPowerBound k ‖x‖) (by positivity)

theorem maxwellDecay (n : ℕ) : ∀ k : ℕ, ∃ C : ℝ, ∀ x,
    ‖x‖^k * ‖iteratedFDeriv ℝ n M x‖ ≤ C := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro k
    cases n with
    | zero =>
      simp only [norm_iteratedFDeriv_zero]
      exact maxwellBaseDecay k
    | succ n =>
      have hh (i : ℕ) (hi : i ∈ Finset.range (n+1)) : ∃ C : ℝ, ∀ x : R3,
          ‖x‖^k * ((n.choose i:ℝ) * ‖iteratedFDeriv ℝ i M x‖ *
            ‖iteratedFDeriv ℝ (n-i) maxwellSlope x‖) ≤ C := by
        obtain ⟨A,hA⟩ := ih i (Finset.mem_range.mp hi) k
        obtain ⟨B,hB⟩ := ih i (Finset.mem_range.mp hi) (k+1)
        refine ⟨(n.choose i:ℝ)*‖maxwellSlope‖*(A+B),fun x => ?_⟩
        calc
          _ ≤ ‖x‖^k * ((n.choose i:ℝ) * ‖iteratedFDeriv ℝ i M x‖ *
              (‖maxwellSlope‖*(1+‖x‖))) := by
                gcongr
                exact slopeDerivBound _ _
          _ = (n.choose i:ℝ)*‖maxwellSlope‖*
                (‖x‖^k*‖iteratedFDeriv ℝ i M x‖ + ‖x‖^(k+1)*‖iteratedFDeriv ℝ i M x‖) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add (hA x) (hB x)) (by positivity)
      choose! C hC using hh
      refine ⟨∑ i ∈ Finset.range (n+1), C i,fun x => ?_⟩
      rw [← norm_iteratedFDeriv_fderiv,maxwellDerivative]
      have he := norm_iteratedFDeriv_smul_le maxwellSmooth maxwellSlope.contDiff x
        (n := n) (by exact WithTop.coe_le_coe.mpr le_top)
      refine (mul_le_mul_of_nonneg_left he (pow_nonneg (norm_nonneg _) k)).trans ?_
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i hi => hC i hi x

noncomputable def schwartzMaxwell : 𝓢(R3, ℝ) :=
  ⟨M,maxwellSmooth,fun k n => maxwellDecay n k⟩
end P23081
