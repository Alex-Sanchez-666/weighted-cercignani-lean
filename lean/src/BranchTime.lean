import BranchKernel
open MeasureTheory Real Set Filter
namespace P23081
variable {s : ℕ} {R c t E M : ℝ}

theorem branchSum (hr : 0 ≤ R) (ht : c*t ≤ 1/16) (hm : 0 ≤ M) (d : ℝ)
    (p : GasTuple (s+1) → ℝ) (x : GasTuple s)
    (hp : ∀ i, ∀ᵐ w : R3, ∀ᵐ n ∂surface, |p (attachParticle d x i w n)| ≤
      M * treeCap R c t (treeEnergy (attachParticle d x i w n)) (s+1)) :
    (∑ i, branchIntegral d p x i) ≤ M * R * treeRate * treeEnergy x *
      treeCap R c t (treeEnergy x) s := by
  refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ => branchBound hr ht hm d p x i (hp i))).trans_eq ?_
  rw [← Finset.sum_mul,← Finset.sum_mul,treeEnergy]
  ring

theorem capDerivative (R c E : ℝ) (s : ℕ) (t : ℝ) :
    HasDerivAt (fun r => treeCap R c r E s) (c * E * treeCap R c t E s) t := by
  have he : HasDerivAt (fun r => -(3/8-c*r)*E) (c*E) t := by
    convert (((((hasDerivAt_id' t).const_mul c).const_sub (3/8)).neg).mul_const E) using 1
    ring
  convert he.exp.const_mul (R^s) using 1
  unfold treeCap decay
  ring

theorem capTime (R c E : ℝ) (s : ℕ) (ht : 0 ≤ t) :
    (∫ r in Ioc 0 t, c * E * treeCap R c r E s) =
      treeCap R c t E s - treeCap R c 0 E s := by
  rw [← intervalIntegral.integral_of_le ht]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r _ => capDerivative R c E s r)
    ((show Continuous (fun r => c * E * treeCap R c r E s) by
      unfold treeCap decay; fun_prop).intervalIntegrable _ _)

theorem branchTime (hr : 0 ≤ R) (hc : 2*R*treeRate ≤ c)
    (ht : 0 ≤ t) (hm : 0 ≤ M) (he : 0 ≤ E) (s : ℕ)
    {g : ℝ → ℝ} (hg : ∀ᵐ r ∂volume.restrict (Ioc 0 t),
      0 ≤ g r ∧ g r ≤ M * R * treeRate * E * treeCap R c r E s) :
    (∫ r in Ioc 0 t, g r) ≤ M/2 * (treeCap R c t E s - treeCap R c 0 E s) := by
  rw [← capTime R c E s ht,← integral_const_mul]
  have hi : Continuous (fun r => M/2 * (c*E*treeCap R c r E s)) := by
    unfold treeCap decay; fun_prop
  apply integral_mono_of_nonneg (hg.mono fun _ h => h.1)
    (hi.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
  filter_upwards [hg] with r h
  refine h.2.trans ?_
  have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hc hm) he) (treeCapNonneg hr c r E s)
  linarith
end P23081
