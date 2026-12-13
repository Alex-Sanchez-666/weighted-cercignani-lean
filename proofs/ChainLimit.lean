import ChainBounds
open MeasureTheory Real Set Filter Topology
namespace P23081
variable {N : ℕ} {d T : ℝ} {z : ℕ → GasFrame N}

theorem boundedTravel {y : ℕ → R3} (f : ℕ → ℝ) (C : ℝ)
    (hb : ∀ k, f k ≤ C) (hs : ∀ k, dist (y k) (y (k+1)) ≤ f (k+1)-f k) :
    CauchySeq y := by
  apply cauchySeq_of_summable_dist
  apply summable_of_sum_range_le (c := C-f 0) (fun _ => dist_nonneg)
  intro n
  exact (Finset.sum_le_sum (s := Finset.range n) (fun k _ => hs k)).trans
    ((Finset.sum_range_sub f n).trans_le (by linarith [hb n]))

structure CollisionChain (d T : ℝ) (z : ℕ → GasFrame N) : Prop where
  bound : ∀ k, (z k).time < T
  step : ∀ k, CollisionStep d (z k) (z (k+1))

theorem CollisionChain.speedBound (h : CollisionChain d T z) (k : ℕ) (i : Fin N) :
    ‖(z k).vel i‖ ≤ √(frameEnergy (z 0)) := by
  have he : frameEnergy (z k) = frameEnergy (z 0) := by
    induction k with
    | zero => rfl
    | succ k ih => exact (h.step k).energy.trans ih
  rw [← he]
  exact le_sqrt_of_sq_le (Finset.single_le_sum (f := fun j => ‖(z k).vel j‖^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i))

theorem CollisionChain.positions (h : CollisionChain d T z) (i : Fin N) :
    CauchySeq (fun k => (z k).pos i) := by
  let c := √(frameEnergy (z 0))
  refine boundedTravel (fun k => (z k).time*c) (T*c)
    (fun k => mul_le_mul_of_nonneg_right (h.bound k).le (sqrt_nonneg _)) ?_
  intro k
  rw [(h.step k).2.1,drift,dist_eq_norm,sub_add_cancel_left,norm_neg,norm_smul,
    Real.norm_eq_abs,abs_of_pos (sub_pos.mpr (h.step k).1),← sub_mul]
  exact mul_le_mul_of_nonneg_left (h.speedBound k i) (sub_nonneg.mpr (h.step k).1.le)

theorem CollisionChain.velocities (h : CollisionChain d T z) (hd : 0 < d) (i : Fin N) :
    CauchySeq (fun k => (z k).vel i) := by
  choose B hb using fun j => (h.positions j).isBounded_range.exists_norm_le
  refine boundedTravel (fun k => frameVirial (z k)/d)
    ((∑ j, B j * √(frameEnergy (z 0)))/d) (fun k => div_le_div_of_nonneg_right ?_ hd.le) ?_
  · apply Finset.sum_le_sum
    intro j _
    refine (real_inner_le_norm _ _).trans ?_
    exact mul_le_mul (hb j _ ⟨k,rfl⟩) (h.speedBound k j) (norm_nonneg _)
      ((norm_nonneg _).trans (hb j _ ⟨k,rfl⟩))
  intro k
  rw [← sub_div,le_div_iff₀ hd,mul_comm]
  exact (h.step k).impulse hd i
end P23081
