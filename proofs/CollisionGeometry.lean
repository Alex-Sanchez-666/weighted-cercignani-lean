import UniformDerivatives
open MeasureTheory Real Set Filter Topology
namespace P23081

noncomputable def relVel (x : R3 × R3) := x.1-x.2
noncomputable def collisionAngle (p : PairState) :=
  arccos (inner ℝ (relVel p.1) (relVel p.2) / (‖relVel p.1‖*‖relVel p.2‖))

theorem pairRelativeOut (z : Phase) :
    relVel (pairMap z).2 = outgoing (relVel z.1) z.2.1 z.2.2 := by
  simp only [relVel,pairMap,jump,shift]
  module

theorem pairRelativeNorm (z : Phase) : ‖relVel (pairMap z).2‖ = ‖relVel z.1‖ := by
  rw [pairRelativeOut]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (out_sq _ _ _)

theorem collisionAngleMeas : Measurable collisionAngle := by
  unfold collisionAngle relVel
  exact measurable_arccos.comp (by fun_prop)

theorem collisionAngleSwap (p : PairState) : collisionAngle (exchange p) = collisionAngle p := by
  simp only [collisionAngle,exchange,Prod.fst_swap,Prod.snd_swap]
  rw [real_inner_comm,mul_comm]

theorem collisionAngleLabels (p : PairState) : collisionAngle (relabel p) = collisionAngle p := by
  have hr (x : R3 × R3) : relVel x.swap = -relVel x := by simp [relVel]
  simp only [collisionAngle,relabel,hr,inner_neg_left,inner_neg_right,neg_neg,norm_neg]

theorem velocityNe : ∀ᵐ z ∂base, relVel z.1 ≠ 0 := by
  have ha : ∀ᵐ p ∂(volume : Measure R3).prod volume, relVel p ≠ 0 := by
    have hm : Measurable relVel := by unfold relVel; fun_prop
    apply (Measure.ae_prod_iff_ae_ae (hm (measurableSet_singleton (0:R3)).compl)).mpr
    filter_upwards with x
    simp [ae_iff,relVel,sub_eq_zero,eq_comm]
  exact Measure.quasiMeasurePreserving_fst.ae ha

theorem collisionAngleMap {z : Phase} (hn : relVel z.1 ≠ 0) (ha : z.2.1 ∈ Ioc 0 (π/2)) :
    collisionAngle (pairMap z) = z.2.1 := by
  unfold collisionAngle
  rw [pairRelativeNorm,pairRelativeOut]
  exact (show arccos (inner ℝ (relVel z.1) (outgoing (relVel z.1) z.2.1 z.2.2) /
      (‖relVel z.1‖*‖relVel z.1‖)) = z.2.1 by rw [← sq]; exact angleOutgoing hn ha _)

theorem hardWeightPositive : ∀ᵐ z ∂base, 0 < hardWeight z := by
  filter_upwards [velocityNe,ae_angle] with z hn ha
  exact mul_pos (norm_pos_iff.mpr hn) (div_pos
    (sin_pos_of_pos_of_lt_pi ha.1 (by linarith [ha.2,pi_pos])) (by norm_num))
end P23081
