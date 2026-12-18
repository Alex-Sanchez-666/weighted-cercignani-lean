import Invariant
open MeasureTheory Real Set Filter Topology
namespace P23081

theorem modeInjective {a : Coeff} (h : ∀ x, mode a x = 0) : a = 0 := by
  obtain ⟨c,b,d⟩ := a
  simp only [mode] at h
  have hc : c = 0 := by simpa using h 0
  subst c
  have hb : b = 0 := by
    have hp := h b
    have hn := h (-b)
    rw [inner_neg_right,norm_neg] at hn
    rw [real_inner_self_eq_norm_sq] at hp hn
    exact norm_eq_zero.mp (by nlinarith)
  subst b
  obtain ⟨u,hu⟩ := exists_norm_eq R3 (show (0:ℝ) ≤ 1 by norm_num)
  have hd : d = 0 := by simpa [hu] using h u
  subst d
  rfl

theorem energyNonneg (t : ℝ) (h : R3 → ℝ) : 0 ≤ energy t h := by
  apply integral_nonneg
  intro x
  have := Mpos x
  have hx := speed_pos x
  positivity

theorem modePos {a : Coeff} (ha : a ≠ 0) : 0 < energy 0 (mode a) := by
  obtain ⟨x,hx⟩ := not_forall.mp (mt modeInjective ha)
  apply integral_pos_of_integrable_nonneg_nonzero (x := x) _ (modeInt 0 a)
  · intro z
    change 0 ≤ M z * speed z ^ (0:ℝ) * mode a z ^ 2
    rw [rpow_zero,mul_one]
    exact mul_nonneg (Mpos _).le (sq_nonneg _)
  · rw [rpow_zero,mul_one]
    exact mul_ne_zero (Mpos x).ne' (pow_ne_zero _ hx)
  · simp only [rpow_zero,mul_one]
    unfold M gaussian mode; fun_prop

theorem energyScale (t s : ℝ) (a : Coeff) :
    energy t (mode (s • a)) = s^2 * energy t (mode a) := by
  unfold energy
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  simp only [mode,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,real_inner_smul_left]
  ring

theorem modeEquiv (t : ℝ) : ∃ C : ℝ, 0 < C ∧
    ∀ a : Coeff, energy t (mode a) ≤ C * energy 0 (mode a) := by
  let S := Metric.sphere (0:Coeff) 1
  have hs : S.Nonempty := by
    obtain ⟨x,hx⟩ := exists_norm_eq Coeff (show (0:ℝ) ≤ 1 by norm_num)
    exact ⟨x,by simpa [S,Metric.mem_sphere] using hx⟩
  obtain ⟨x,hx,hmin⟩ := (isCompact_sphere _ _).exists_isMinOn hs (modeEnergyContinuous 0)
  obtain ⟨y,_,hmax⟩ := (isCompact_sphere _ _).exists_isMaxOn hs (modeEnergyContinuous t)
  have hp : 0 < energy 0 (mode x) := modePos (by intro he; simp [he] at hx)
  let C := (1+energy t (mode y)) / energy 0 (mode x)
  have hc : 0 < C := div_pos (by linarith [energyNonneg t (mode y)]) hp
  refine ⟨C,hc,?_⟩
  intro a
  by_cases h : a = 0
  · simp [h,energy,mode]
  let u := ‖a‖⁻¹ • a
  have hu : u ∈ S := by
    simp [S,u,norm_smul,norm_ne_zero_iff.mpr h]
  have he : energy t (mode u) ≤ C * energy 0 (mode u) := by
    apply (show energy t (mode u) ≤ energy t (mode y) from hmax hu).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left (show energy 0 (mode x) ≤ energy 0 (mode u)
      from hmin hu) hc.le)
    unfold C
    rw [div_mul_cancel₀ _ hp.ne']
    linarith
  have he' := mul_le_mul_of_nonneg_left he (sq_nonneg ‖a‖)
  rw [← energyScale,mul_left_comm,← energyScale,show ‖a‖ • u = a by
    unfold u; rw [smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr h),one_smul]] at he'
  exact he'
end P23081
