import EnergyLift
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

def liftB (b : Vel d) (u : Vel d → ℝ) (x : Vel d) := ⟪b,x⟫ * u x
variable {u w : ℕ → Vel d → ℝ} {v z : Vel d → ℝ}

lemma liftB_bound (b : Vel d) (v : Vel d → ℝ) (x : Vel d) :
    (liftB b v x)^2 ≤ ‖b‖^2 * (liftE v x)^2 := by
  rw [liftB,liftE,mul_pow,mul_pow,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rw [← mul_pow,← sq_abs ⟪b,x⟫]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2

lemma liftB_sq (b : Vel d) (hv : SqInt v) (he : SqInt (liftE v)) : SqInt (liftB b v) := by
  have hm : Measurable (liftB b v) := by unfold liftB; have := hv.meas; fun_prop
  refine ⟨hm,(he.int.const_mul (‖b‖^2)).mono ((hm.pow_const _).aestronglyMeasurable) ?_⟩
  filter_upwards with x
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (liftB b v x)),
    abs_of_nonneg (mul_nonneg (sq_nonneg ‖b‖) (sq_nonneg (liftE v x)))]
  exact liftB_bound _ _ _

lemma Strong2.moment (b : Vel d) (hu : ∀ n, SqInt (u n)) (hv : SqInt v)
    (hi : ∀ n, SqInt (liftE (u n))) (hj : SqInt (liftE v))
    (ht : Strong2 (liftE ∘ u) (liftE v)) : Strong2 (liftB b ∘ u) (liftB b v) := by
  have h := (show Tendsto _ _ _ from ht).const_mul (‖b‖^2)
  rw [mul_zero] at h
  refine squeeze_zero (fun _ => mass2_nn _) (fun n => ?_) h
  rw [mass2,mass2,← integral_const_mul]
  apply integral_mono ((liftB_sq b (hu n) (hi n)).sub (liftB_sq b hv hj)).int
    (((hi n).sub hj).int.const_mul _)
  intro x
  simpa only [comp_apply,liftB,liftE,Pi.sub_apply,mul_sub] using liftB_bound b (u n - v) x

theorem Strong2.pair (h : Strong2 u v) (k : Strong2 w z) (hu : ∀ n, SqInt (u n))
    (hw : ∀ n, SqInt (w n)) (hv : SqInt v) (hz : SqInt z) :
    Tendsto (fun n => pair2 (u n) (w n)) atTop (𝓝 (pair2 v z)) := by
  simp_rw [← fun n => (hu n).inner (hw n), ← hv.inner hz]
  exact (h.to_vec hu hv).inner (𝕜:=ℝ) (k.to_vec hw hz)

lemma pair_first (b : Vel d) (v : Vel d → ℝ) :
    pair2 (liftB b v) v = ∫ x, ⟪b,x⟫ * (v x)^2 := by
  simp only [pair2,liftB,sq,mul_assoc]

end P23081.V3

