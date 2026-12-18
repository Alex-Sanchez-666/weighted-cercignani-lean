import GrazingLaw
import StripIntegral
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {ν t L r : ℝ}

lemma belt_mass (d : ℕ) (ν : ℝ) (ht : SmallAngle t) :
    (∫ _x : ℝ, 1 ∂beta d (belt d ν t)) = t^(-ν) := by
  have hp := ht.1
  rw [belt,strip_integral d ht.front measurableSet_Ioo measurable_const
    (fun _ _ => by positivity),setIntegral_const,smul_eq_mul,Real.volume_real_Ioo_of_le
    (by linarith : t ≤ 2*t),show 2*t-t=t by ring,mul_one]
  conv_lhs => lhs; rw [← Real.rpow_one t]
  rw [← Real.rpow_add hp,show 1+(-1-ν) = -ν by ring]

lemma belt_angular (hd : 2 ≤ d) (ν : ℝ) (ht : SmallAngle t) : Angular d (belt d ν t) := by
  have hp := ht.1
  have ha : ∀ _x ∈ Ioo t (2*t), 0 ≤ t^(-1-ν) := fun _ _ => by positivity
  refine ⟨hd,belt_meas _ _ _,strip_nonneg d ha,
    strip_integrable d ht.front measurableSet_Ioo measurable_const ha ?_,?_⟩
  · exact (show Continuous (fun x : ℝ => t^(-1-ν)*x^2) by fun_prop).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  rw [belt,strip_integral d ht.front measurableSet_Ioo measurable_const ha]
  have hi : IntegrableOn (fun θ : ℝ => t^(-1-ν)*θ^2) (Ioo t (2*t)) :=
    (show Continuous (fun x : ℝ => t^(-1-ν)*x^2) by fun_prop).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  refine lt_of_lt_of_le ?_ (setIntegral_mono_on
    (integrableOn_const (C := t^(-1-ν)*t^2) (by rw [Real.volume_Ioo]; finiteness)) hi measurableSet_Ioo ?_)
  · rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioo_of_le (by linarith : t ≤ 2*t)]
    exact mul_pos (by linarith) (by positivity)
  intro x hx
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le hx.1.le _) (by positivity)

end P23081.V3

