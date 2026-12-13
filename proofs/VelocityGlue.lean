import CompactMean
open MeasureTheory Real Set Filter
namespace P23081
variable {g : R3 → ℝ} {x y : R3}

open Topology Metric

theorem velocityGlue {f : ℕ → R3 → ℝ} (hf : ∀ n, Continuous (f n))
    (h : ∀ j : ℕ, ∃ u : C(R3,ℝ), MeanLimit (closedBall 0 (j:ℝ)) f u) :
    ∃ u : R3 → ℝ, Continuous u ∧ ∀ S, IsCompact S → MeanLimit S f u := by
  choose u hu using h
  have hh (x : R3) : ∃ j : ℕ, ‖x‖ < (j:ℝ) := exists_nat_gt _
  choose i hi using hh
  let v := fun x => u (i x) x
  have he (j : ℕ) : EqOn v (u j) (ball 0 j) := by
    intro x hx
    rw [mem_ball,dist_zero_right] at hx
    let r := min (i x : ℝ) (j:ℝ)
    have h1 := (hu (i x)).shrink (isCompact_closedBall _ _) hf (u _).continuous
      (closedBall_subset_closedBall (min_le_left (i x : ℝ) (j:ℝ)))
    have h2 := (hu j).shrink (isCompact_closedBall _ _) hf (u _).continuous
      (closedBall_subset_closedBall (min_le_right (i x : ℝ) (j:ℝ)))
    exact h1.unique h2 (isCompact_closedBall _ _) hf (u _).continuous (u _).continuous
      isOpen_ball ball_subset_closedBall (show x ∈ ball 0 r by
        rw [mem_ball,dist_zero_right]; exact lt_min (hi x) hx)
  refine ⟨v,continuous_iff_continuousAt.mpr ?_,?_⟩
  · intro x
    apply (u (i x)).continuous.continuousAt.congr
    filter_upwards [isOpen_ball.mem_nhds (show x ∈ ball 0 (i x : ℝ) by
      rw [mem_ball,dist_zero_right]; exact hi x)] with y hy
    exact (he _ hy).symm
  intro S hs
  obtain ⟨R,hR⟩ := hs.isBounded.subset_closedBall (0:R3)
  obtain ⟨j,hj⟩ := exists_nat_gt R
  have hS := hR.trans (closedBall_subset_ball hj)
  have ht := (hu j).shrink (isCompact_closedBall _ _) hf (u _).continuous
    (hS.trans ball_subset_closedBall)
  unfold MeanLimit at *
  apply ht.congr
  intro n
  apply setIntegral_congr_fun hs.measurableSet
  intro x hx
  simp only [he _ (hS hx)]
end P23081
