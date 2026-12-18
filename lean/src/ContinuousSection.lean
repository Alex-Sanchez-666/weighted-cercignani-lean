import ContinuousImpact
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {g : GasField} {T t A : ℝ}

lemma section_continuous (hc : GasControl g T A) (ht : t ∈ Icc 0 T)
    (hT : T ≤ 1/16) (h : SliceCont g T) :
    Continuous fun z : R3 × R3 => gasQ (g t z.1) (g t z.1) z.2 := by
  rw [continuous_iff_continuousAt]
  intro z
  let R := speed z.2+1
  have hv : ∀ᶠ y : R3 × R3 in 𝓝 z, speed y.2 < R :=
    (show Continuous fun y : R3 × R3 => speed y.2 by unfold speed; fun_prop).tendsto z
      |>.eventually (gt_mem_nhds (by unfold R; linarith))
  let F := fun y : R3 × R3 => fun w => ∫ a, gasTerm (g t y.1) (g t y.1) y.2 w a ∂angles
  apply continuousAt_of_dominated (F := F)
    (bound := fun w => (angles.real univ * (A*A*R)) * gasPartner w)
  · exact Eventually.of_forall fun y => (partnerInt hc hc hT ht y.1 y.2).aestronglyMeasurable
  · filter_upwards [hv] with y hy
    filter_upwards with w
    have hA := hc.pos
    have ha := speed_pos y.2
    have hb : 0 ≤ gasPartner w := mul_nonneg (speed_pos w).le (exp_pos _).le
    have hi := norm_integral_le_of_norm_le (integrable_const (μ := angles)
      (A*A*R * gasPartner w)) (f := gasTerm (g t y.1) (g t y.1) y.2 w)
      (Eventually.of_forall fun a => by
        rw [Real.norm_eq_abs]
        refine (gasTermBound hc.pos hc.pos hc.bound hc.bound hT ht y.1 y.2 w a).trans ?_
        apply mul_le_mul_of_nonneg_right _ hb
        exact (mul_le_of_le_one_right (by positivity)
          (flight_small (ht.2.trans hT) _ _)).trans
          (mul_le_mul_of_nonneg_left hy.le (by positivity)))
    rw [integral_const,smul_eq_mul,← mul_assoc] at hi
    exact hi
  · exact gasPartnerInt.const_mul _
  exact ae_of_all _ fun w => (impact_continuous hc ht hT h w).continuousAt

end P23081.V3

