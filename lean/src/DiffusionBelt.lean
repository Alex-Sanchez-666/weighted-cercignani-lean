import TraceAverage
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {F : Phase d → ℝ} {t θ : ℝ}

lemma diff_belt_bound (ht : SmallAngle t) (hx : θ ∈ Ioo t (2*t)) :
    ENNReal.ofReal (t^(-1-(2:ℝ))) * ENNReal.ofReal (θ^2) ≤ ENNReal.ofReal (4/t) := by
  have hp := ht.1
  rw [← ENNReal.ofReal_mul (by positivity),show (-1-(2:ℝ)) = -((3:ℕ):ℝ) by norm_num,
    Real.rpow_neg hp.le,Real.rpow_natCast]
  apply ENNReal.ofReal_le_ofReal
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hp.trans hx.1).le hx.2.le 2)
    (by positivity : 0 ≤ (t^3)⁻¹)).trans_eq ?_
  field_simp
  ring

lemma diff_belt_form (hd : 2 ≤ d) (hf : ContDiff ℝ 1 F)
    (v : Vel d) (r : ℝ) (ht : SmallAngle t) :
    form (foldB (belt d 2 t)) (F ∘ state v r) ≤
      (area d * 4) * circleCost F v r := by
  obtain ⟨c⟩ := has_circle hd
  have hp := ht.1
  have hz := hf.continuous.measurable.comp (state_cont_right v r).measurable
  rw [orbit_form hd c hz (belt_meas d _ _),belt,
    strip_int _ ht.front measurableSet_Ioo measurable_const (c.energy_meas hz),
    arcFactor,mul_comm (surf d univ),mul_assoc,mul_assoc,
    ← lintegral_const_mul' _ _ (measure_ne_top _ _)]
  apply mul_le_mul_of_nonneg_left _ (zero_le _)
  calc
    _ ≤ ∫⁻ _ : ℝ in Ioo t (2*t), ENNReal.ofReal (4/t) * circleCost F v r := by
      apply setLIntegral_mono' measurableSet_Ioo
      intro x hx
      dsimp only
      rw [mul_left_comm]
      refine (mul_le_mul_of_nonneg_left (trace_average c v r hf (hp.trans hx.1)) (zero_le _)).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (diff_belt_bound ht hx) (zero_le _)
    _ = _ := by
      rw [setLIntegral_const,Real.volume_Ioo,show 2*t-t=t by ring,mul_right_comm,
        ← ENNReal.ofReal_mul (by positivity),div_mul_cancel₀ _ hp.ne']
      norm_num

end P23081.V3

