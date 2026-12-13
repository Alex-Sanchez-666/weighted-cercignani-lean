import FixedInformation
open MeasureTheory Real Set Filter Topology
namespace P23081
variable {h : R3 → ℝ} {T e A B d t r c C : ℝ} {f : GasField}

noncomputable def angularMoment (b : ℝ → ℝ) :=
  2*π*(∫ t in Ioc 0 (π/2), t^2 * folded b t)

noncomputable def relativeMoment (γ : ℝ) :=
  ∫ z : R3 × R3, M z.1 * M z.2 * ‖z.1-z.2‖^(γ+2) ∂volume.prod volume

theorem angularMomentEq (K : Kernel) :
    (∫ a : ℝ × ℝ, a.1^2 * |folded K.b a.1| ∂angles) = angularMoment K.b := by
  unfold angles angularMoment
  have eq : (∫ t in Ioc 0 (π/2), t^2 * |folded K.b t|) =
      ∫ t in Ioc 0 (π/2), t^2 * folded K.b t := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [abs_of_nonneg (folded_pos K ht)]
  have aux := integral_prod_mul (μ := volume.restrict (Ioc (0:ℝ) (π/2)))
    (ν := volume.restrict (Ioc (0:ℝ) (2*π))) (fun t => t^2 * |folded K.b t|) (fun _ => (1:ℝ))
  simp only [mul_one,eq,integral_const,Measure.restrict_apply_univ,Measure.real,
    Real.volume_Ioc,sub_zero,ENNReal.toReal_ofReal (by positivity : 0 ≤ 2*π),smul_eq_mul] at aux
  rw [aux,mul_comm]

theorem jumpMomentBound (K : Kernel) :
    4*(∫ z, ‖jump z‖^2 ∂collisionMeasure K) ≤ angularMoment K.b * relativeMoment K.γ := by
  have hi := (gaussianPair (show -3 < K.γ+2 by linarith [K.soft])).mul_prod (angleInt K)
  have hj := (integrable_withDensity_iff_integrable_smul' (weight_meas K).ennreal_ofReal
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))).mp (boltzmann K).finite
  unfold collisionMeasure
  rw [integral_withDensity_eq_integral_toReal_smul (weight_meas K).ennreal_ofReal
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)),← integral_const_mul,← angularMomentEq,mul_comm,
    relativeMoment,← integral_prod_mul]
  apply integral_mono (hj.const_mul 4) hi
  intro z
  simp only [boltzmann,ENNReal.toReal_ofReal (weight_nonneg K z),smul_eq_mul]
  have hs : ‖jump z‖^2 ≤ ‖z.1.1-z.1.2‖^2 * z.2.1^2/4 := shift_bound _ _ _
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs (weight_nonneg K z))
    (by norm_num : (0:ℝ) ≤ 4)).trans ?_
  by_cases h : ‖z.1.1-z.1.2‖ = 0
  · rw [h]
    simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_mul,zero_div,mul_zero]
    unfold M gaussian
    positivity
  rw [rpow_add (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h)),
    show ‖z.1.1-z.1.2‖^(2:ℝ) = ‖z.1.1-z.1.2‖^2 by norm_cast]
  unfold weight
  exact le_of_eq (by ring)
end P23081
