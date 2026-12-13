import Gaussian
open MeasureTheory Set Real
namespace P23081

abbrev Phase := (R3 × R3) × (ℝ × ℝ)
noncomputable def angles := (volume.restrict (Ioc (0:ℝ) (π/2))).prod
  (volume.restrict (Ioc (0:ℝ) (2*π)))
noncomputable def base : Measure Phase := (volume.prod volume).prod angles
noncomputable def folded (b : ℝ → ℝ) (t : ℝ) := (b t + b (π-t))*sin t

structure Kernel where
  γ : ℝ
  soft : -3 < γ
  b : ℝ → ℝ
  meas : Measurable b
  pos : ∀ t ∈ Ioc (0:ℝ) π, 0 ≤ b t
  angular : IntegrableOn (fun t => t^2 * folded b t) (Ioc 0 (π/2))
  active : 0 < ∫ t in Ioc 0 (π/2), t^2 * folded b t

noncomputable def weight (K : Kernel) (z : Phase) :=
  M z.1.1 * M z.1.2 * ‖z.1.1-z.1.2‖^K.γ * |folded K.b z.2.1|
noncomputable def collisionMeasure (K : Kernel) : Measure Phase :=
  base.withDensity (fun z => ENNReal.ofReal (weight K z))

theorem weight_meas (K : Kernel) : Measurable (weight K) := by
  have hb := K.meas
  unfold weight M gaussian folded
  fun_prop

theorem weight_nonneg (K : Kernel) (z : Phase) : 0 ≤ weight K z := by
  unfold weight M gaussian
  positivity

theorem folded_pos (K : Kernel) {t : ℝ} (ht : t ∈ Ioc 0 (π/2)) :
    0 ≤ folded K.b t := by
  have h : t ≤ π := by linarith [ht.1,ht.2]
  exact mul_nonneg (add_nonneg (K.pos t ⟨ht.1,h⟩)
    (K.pos _ ⟨by linarith [ht.1,ht.2],by linarith [ht.1]⟩))
    (sin_nonneg_of_nonneg_of_le_pi ht.1.le h)

theorem angleInt (K : Kernel) :
    Integrable (fun a : ℝ × ℝ => a.1^2 * |folded K.b a.1|) angles := by
  have hi : Integrable (fun _ : ℝ => (1:ℝ)) (volume.restrict (Ioc 0 (2*π))) :=
    integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne)
  simpa [angles,abs_mul,abs_pow, sq_abs] using K.angular.abs.mul_prod hi

theorem jumpInt (K : Kernel) (j : Phase → R3) (hm : Measurable j)
    (hj : ∀ z, ‖j z‖^2 ≤ ‖z.1.1-z.1.2‖^2 * z.2.1^2 / 4) :
    Integrable (fun z => ‖j z‖^2) (collisionMeasure K) := by
  apply (integrable_withDensity_iff_integrable_smul' (weight_meas K).ennreal_ofReal
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))).mpr
  have hi := (gaussianPair (show -3 < K.γ+2 by linarith [K.soft])).mul_prod (angleInt K)
  apply (hi.div_const 4).mono'
  · have hw := weight_meas K
    fun_prop
  filter_upwards with z
  simp only [smul_eq_mul,ENNReal.toReal_ofReal (weight_nonneg K z),Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (weight_nonneg K z) (sq_nonneg ‖j z‖))]
  apply (mul_le_mul_of_nonneg_left (hj z) (weight_nonneg K z)).trans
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
