import GasPicard
open MeasureTheory Real Set Filter
namespace P23081
theorem positivePrimitive {t c : ℝ} {p q : ℝ → ℝ} (ht : 0 ≤ t) (hc : 0 ≤ c)
    (hq : IntegrableOn q (Ioc 0 t))
    (hp : ∀ s ∈ Icc 0 t, p s = c + ∫ r in Ioc 0 s, q r)
    (hs : ∀ s ∈ Icc 0 t, p s ≤ 0 → 0 ≤ q s) : 0 ≤ p t := by
  have hi : IntegrableOn q (uIcc 0 t) := by
    rw [uIcc_of_le ht]
    exact (integrableOn_Icc_iff_integrableOn_Ioc).mpr hq
  have hu := intervalIntegral.continuousOn_primitive_interval hi
  rw [uIcc_of_le ht] at hu
  have hv : ContinuousOn p (Icc 0 t) := by
    apply (continuousOn_const (c := c) |>.add hu).congr
    intro s h
    exact (hp s h).trans (by dsimp only; rw [intervalIntegral.integral_of_le h.1])
  have hk := isCompact_Icc.of_isClosed_subset
    (hv.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Ici (a := 0))) inter_subset_left
  have hz : 0 ≤ p 0 := by simpa [hp 0 (left_mem_Icc.mpr ht)] using hc
  obtain ⟨a,ha,hm⟩ := hk.exists_isMaxOn ⟨0,left_mem_Icc.mpr ht,hz⟩ continuousOn_id
  have hn : 0 ≤ ∫ s in Ioc a t, q s := by
    apply setIntegral_nonneg measurableSet_Ioc
    intro s h
    have hy : s ∈ Icc 0 t := ⟨ha.1.1.trans h.1.le,h.2⟩
    apply hs s hy
    by_contra! hh
    exact h.1.not_ge (hm (show s ∈ Icc 0 t ∩ p ⁻¹' Ici 0 from ⟨hy,hh.le⟩))
  have h1 := (intervalIntegrable_iff_integrableOn_Ioc_of_le ha.1.1).mpr
    (hq.mono_set (Ioc_subset_Ioc_right ha.1.2))
  have h2 := (intervalIntegrable_iff_integrableOn_Ioc_of_le ha.1.2).mpr
    (hq.mono_set (Ioc_subset_Ioc_left ha.1.1))
  have h3 := intervalIntegral.integral_add_adjacent_intervals h1 h2
  rw [intervalIntegral.integral_of_le ha.1.1,intervalIntegral.integral_of_le ha.1.2,
    intervalIntegral.integral_of_le ht] at h3
  have h4 : 0 ≤ p a := ha.2
  rw [hp a ha.1] at h4
  rw [hp t (right_mem_Icc.mpr ht),← h3,← add_assoc]
  exact add_nonneg h4 hn

theorem angleSinNonneg : ∀ᵐ a ∂angles, 0 ≤ sin a.1 := by
  unfold angles
  have hh : ∀ᵐ a ∂volume.restrict (Ioc (0:ℝ) (π/2)), 0 ≤ sin a := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with a ha
    exact sin_nonneg_of_nonneg_of_le_pi ha.1.le (by linarith [ha.2,pi_pos])
  exact Measure.quasiMeasurePreserving_fst.ae hh

theorem gainSign {f : GasField} {s : ℝ} {x v : R3} (hf : f s x v ≤ 0) :
    0 ≤ gasQ (gasPlus f s x) (gasPlus f s x) v := by
  apply integral_nonneg
  intro w
  apply integral_nonneg_of_ae
  filter_upwards [angleSinNonneg] with a ha
  change 0 ≤ gasTerm _ _ _ _ _
  rw [gasTerm,show gasPlus f s x v = 0 from max_eq_right hf,zero_mul,sub_zero]
  exact mul_nonneg (mul_nonneg (norm_nonneg _) (div_nonneg ha (by norm_num)))
    (mul_nonneg (le_max_right _ _) (le_max_right _ _))
end P23081
