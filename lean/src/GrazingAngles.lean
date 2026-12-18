import GrazingLaw
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {t ν δ : ℝ} {Z : Dir d → ℝ}

lemma belt_kernel (hv : 0 ≤ ν) (hn : ν ≤ 2) (ht : SmallAngle t) {x : ℝ} (hx : x ∈ Ioo t (2*t)) :
    t^(-1-ν) ≤ 8*x^(-1-ν) := by
  have hp := ht.1
  have ha := hp.trans hx.1
  rw [show -1-ν = -(1+ν) by ring,Real.rpow_neg hp.le,Real.rpow_neg ha.le,
    ← one_div,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  refine (Real.rpow_le_rpow ha.le hx.2.le (by linarith : 0 ≤ 1+ν)).trans ?_
  rw [Real.mul_rpow (by norm_num) hp.le]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  refine (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) (by linarith : 1+ν ≤ 3)).trans ?_
  norm_num

lemma belt_to_annular (d : ℕ) (hv : 0 ≤ ν) (hn : ν ≤ 2) (ht : SmallAngle t)
    {G : ℝ → ℝ≥0∞} (hg : Measurable G) :
    (∫⁻ x, G x ∂beta d (belt d ν t)) ≤ 8 * annular G ν t := by
  rw [belt,strip_int d ht.front measurableSet_Ioo measurable_const hg,annular,
    ← lintegral_const_mul' _ _ (by finiteness)]
  apply setLIntegral_mono' measurableSet_Ioo
  intro x hx
  dsimp only [arcSing]
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (zero_le _)
  simpa only [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 8), ENNReal.ofReal_ofNat] using
    ENNReal.ofReal_le_ofReal (belt_kernel hv hn ht hx)

lemma grazing_cumulative (d : ℕ) (hn : ν < 2) (hd : δ ∈ Ioc 0 1)
    {G : ℝ → ℝ≥0∞} (hg : Measurable G) :
    (∫⁻ x, G x ∂beta d (grazingLaw d ν δ)) =
    ENNReal.ofReal ((2-ν)*δ^(ν-2)) * cumulative G ν δ := by
  have hδ := hd.1
  have hv := sub_pos.mpr hn
  rw [grazingLaw,strip_int (g:=fun x => ((2-ν)*δ^(ν-2))*x^(-1-ν)) d (grazing_front hd) measurableSet_Ioo
    (measurable_const.mul (measurable_id.pow_const _)) hg,cumulative,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr; intro x
  dsimp only [arcSing]
  rw [ENNReal.ofReal_mul (by positivity),mul_assoc]

theorem belt_form (hd : 2 ≤ d) (hZ : Measurable Z)
    (hv : 0 ≤ ν) (hn : ν < 2) (hδ : δ ∈ Ioc 0 1) (ht : SmallAngle t) :
    form (foldB (belt d ν t)) Z ≤ 8 * form (foldB (grazingLaw d ν δ)) Z := by
  obtain ⟨c⟩ := has_circle hd
  have hm := c.energy_meas hZ
  rw [orbit_form hd c hZ (belt_meas _ _ _),orbit_form hd c hZ (grazing_meas _ _ _),
    grazing_cumulative _ hn hδ hm,mul_left_comm 8]
  exact mul_le_mul_of_nonneg_left ((belt_to_annular d hv hn.le ht hm).trans
    (mul_le_mul_of_nonneg_left (annular_uniform (c.energy_double hZ) hn hδ ht) (zero_le _))) (zero_le _)

end P23081.V3

