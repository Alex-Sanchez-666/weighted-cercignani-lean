import CloudScores
open MeasureTheory Real Set Filter
namespace P23081

noncomputable def damping (t Y s : ℝ) := exp (-(t-s)*Y)

theorem dampingInt (t Y : ℝ) : IntegrableOn (damping t Y) (Ioc 0 t) :=
  (show Continuous (damping t Y) by unfold damping; fun_prop).integrableOn_Icc.mono_set Ioc_subset_Icc_self

theorem dampShort {t Y : ℝ} (ht : 0 ≤ t) (hy : 0 ≤ Y) :
    (∫ s in Ioc 0 t, damping t Y s) ≤ t := by
  have h := setIntegral_mono_on (dampingInt t Y) (integrableOn_const (C := (1:ℝ))
    measure_Ioc_lt_top.ne) measurableSet_Ioc (fun s hs =>
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (sub_nonneg.mpr hs.2)) hy))
  rw [setIntegral_const,smul_eq_mul,mul_one,Real.volume_real_Ioc,sub_zero,max_eq_left ht] at h
  exact h

theorem dampLong (t : ℝ) {Y : ℝ} (hy : 0 < Y) :
    (∫ s in Ioc 0 t, damping t Y s) ≤ 1/Y := by
  have he (s : ℝ) : damping t Y s = exp (-Y*t) * exp (Y*s) := by
    rw [damping,← exp_add]; ring_nf
  simp_rw [he]
  rw [integral_const_mul]
  have ht := setIntegral_mono_set (integrableOn_exp_mul_Iic hy t)
    (Eventually.of_forall fun x => (exp_pos _).le)
    (Eventually.of_forall (show ∀ s ∈ Ioc (0:ℝ) t, s ∈ Iic t from fun s hs => hs.2))
  rw [integral_exp_mul_Iic hy] at ht
  refine (mul_le_mul_of_nonneg_left ht (exp_pos _).le).trans_eq ?_
  rw [← mul_div_assoc,← exp_add,show -Y*t + Y*t = 0 by ring,exp_zero]

theorem dampVelocity {t Y u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) (hy : u^2 ≤ Y) :
    (1+u) * (∫ s in Ioc 0 t, damping t Y s) ≤ t + √t := by
  have hn := (sq_nonneg u).trans hy
  have hb := dampShort ht hn
  rw [add_mul,one_mul]
  apply add_le_add hb
  rcases le_total (u*√t) 1 with h|h
  · refine (mul_le_mul_of_nonneg_left hb hu).trans ?_
    nlinarith [Real.sq_sqrt ht,mul_le_mul_of_nonneg_right h (sqrt_nonneg t),
      congrArg (fun x : ℝ => u*x) (Real.sq_sqrt ht)]
  have hp : 0 < u := lt_of_le_of_ne hu (by intro he; rw [← he,zero_mul] at h; linarith)
  have hY := (sq_pos_of_pos hp).trans_le hy
  refine (mul_le_mul_of_nonneg_left (dampLong t hY) hu).trans ?_
  rw [← mul_div_assoc,mul_one,div_le_iff₀ hY]
  nlinarith [mul_le_mul_of_nonneg_left h hu,mul_le_mul_of_nonneg_left hy (sqrt_nonneg t)]

theorem cloudDamping {t : ℝ} (ht : 0 ≤ t) (x v : R3) :
    (∫ s in Ioc 0 t, speed v * damping t (cloudY t x v) s) ≤ t + √t := by
  rw [integral_const_mul]
  exact dampVelocity ht (norm_nonneg v) (le_add_of_nonneg_left (sq_nonneg _))
end P23081
