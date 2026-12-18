import PowerAngular
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {s t u ν L U : ℝ} {F : ℝ → ℝ}

lemma inv_interval (ht : 0 < t) (hu : t ≤ u) :
    (∫ θ : ℝ in Ioc t u, θ⁻¹) = log u - log t := by
  have hm := ht.trans_le hu
  rw [← intervalIntegral.integral_of_le hu,integral_inv_of_pos ht hm,
    Real.log_div hm.ne' ht.ne']

lemma inv_int (ht : 0 < t) (hu : t ≤ u) :
    IntegrableOn (fun θ : ℝ => θ⁻¹) (Ioc t u) := by
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hu).mp
  simpa only [Real.rpow_neg_one] using
    (intervalIntegral.intervalIntegrable_rpow (a:=t) (b:=u) (μ:=volume) (r:=-1)
      (Or.inr (by rw [uIcc_of_le hu]; simp [ht.not_ge])))

lemma inv_model_bound (hf : KickShape F) (ht : 0 < t) (hu : t ≤ u)
    (h : ∀ θ ∈ Ioc t u, L ≤ F (s*θ) ∧ F (s*θ) ≤ U) :
    L*(log u-log t) ≤ modelCost F 0 s u ∧
    modelCost F 0 s u ≤ lowCost 0 s t + U*(log u-log t) := by
  have hi := hf.singular_int (by norm_num : (0:ℝ) < 2) s (ht.trans_le hu).le
  have hh := hi.mono_set (Ioc_subset_Ioc_left ht.le)

  rw [← inv_interval ht hu,modelCost,split_Ioc hi ht.le hu,
    ← integral_const_mul,← integral_const_mul]
  have hk := inv_int ht hu
  constructor
  · apply le_add_of_nonneg_of_le
    · exact setIntegral_nonneg measurableSet_Ioc (fun _ hx => hf.singular_pos _ _ hx.1)
    apply setIntegral_mono_on (hk.const_mul _) hh measurableSet_Ioc
    intro θ hx
    rw [singularPart,sub_zero,Real.rpow_neg_one,mul_comm L]
    exact mul_le_mul_of_nonneg_left (h θ hx).1 (inv_nonneg.mpr (ht.trans hx.1).le)
  apply add_le_add (hf.low_upper (by norm_num) s ht.le)
  apply setIntegral_mono_on hh (hk.const_mul _) measurableSet_Ioc
  intro θ hx
  rw [singularPart,sub_zero,Real.rpow_neg_one,mul_comm U]
  exact mul_le_mul_of_nonneg_left (h θ hx).2 (inv_nonneg.mpr (ht.trans hx.1).le)

end P23081.V3

