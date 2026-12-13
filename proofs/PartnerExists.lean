import PartnerEstimate
open MeasureTheory Real Set Filter
namespace P23081
variable {g : R3 → ℝ} {x y : R3}

open Metric

theorem partnerExists {S : Set R3} (hs : IsCompact S) :
    ∃ ρ, PartnerWeight ρ ∧ Disjoint S (tsupport ρ) := by
  obtain ⟨R,hR⟩ := hs.isBounded.subset_closedBall (0:R3)
  let u := (|R|+2) • sphereDir 0 0
  have hu : ‖u‖ = |R|+2 := by
    unfold u
    rw [norm_smul,sphereUnit,mul_one,Real.norm_of_nonneg (by positivity)]
  let F := fun y => max (1-dist y u) 0
  have hc : Continuous F := by unfold F; fun_prop
  have hn : 0 ≤ F := fun _ => le_max_right _ _
  have ht : tsupport F ⊆ closedBall u 1 := by
    apply closure_minimal _ isClosed_closedBall
    intro y hy
    by_contra he
    have hh : 1 < dist y u := lt_of_not_ge he
    exact hy (max_eq_right (by linarith : 1-dist y u ≤ 0))
  have hF : HasCompactSupport F := (isCompact_closedBall _ _).of_isClosed_subset
    (isClosed_tsupport _) ht
  have hi := hc.integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := volume)
    hF hn (by simp [F] : F u ≠ 0)
  refine ⟨fun y => F y * (∫ z, F z)⁻¹,⟨hc.mul continuous_const,hF.mul_right,
    fun y => mul_nonneg (hn y) (inv_pos.mpr hi).le,?_⟩,?_⟩
  · rw [integral_mul_const,mul_inv_cancel₀ hi.ne']
  apply Disjoint.mono_right tsupport_mul_subset_left
  apply Set.disjoint_left.mpr
  intro y hy he
  have hh := hR hy
  rw [mem_closedBall,dist_zero_right] at hh
  have hh' := ht he
  rw [mem_closedBall,dist_comm] at hh'
  have hh2 := dist_triangle u y (0:R3)
  rw [dist_zero_right,dist_zero_right] at hh2
  linarith [le_abs_self R]
end P23081
