import BeltFamily
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {ν δ t γ Γ L r H₀ : ℝ} {S : ℝ → ℝ} {f : Density d} {F : Phase d → ℝ}

lemma belt_cost (d : ℕ) (ν : ℝ) (ht : SmallAngle t) (hr : 0 < r) (he : 1 ≤ r*t) :
    H (beta d (belt d ν t)) r = t^(-ν) := by
  have hp := ht.1
  rw [← belt_mass d ν ht,H,belt,strip_integral d ht.front measurableSet_Ioo measurable_const
    (fun _ _ => by positivity),strip_integral d ht.front measurableSet_Ioo measurable_const
    (fun _ _ => by positivity)]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro x hx
  have hl : 1 ≤ r^2*x^2 := by
    rw [← mul_pow]
    exact one_le_pow₀ (he.trans (mul_le_mul_of_nonneg_left hx.1.le hr.le))
  simp only [min_eq_left hl]

lemma belt_charge (d : ℕ) (γ : ℝ) (hn : ν ≤ 2) (hL : 1 ≤ L)
    {q : ℝ} (hq : q ≤ γ+ν) (n : ℝ≥0∞) (hr : 0 < r) :
    (ENNReal.ofReal (L^2))⁻¹ * bandWt (power q) n L r ≤
      ENNReal.ofReal (rawA d (adaptiveBelt d ν (followScale L)) γ r) := by
  by_cases hh : 4*L ≤ r
  · have hs : 1 ≤ r := by linarith
    have ht := (follow_small hL).small _ hr
    have he : 1 ≤ r*followScale L r := by
      rw [follow_exact hh,mul_div_cancel₀ _ hr.ne']; exact hL
    rw [bandWt,indicator_of_mem (show r ∈ Ici (4*L) from hh),capWt,wt,max_eq_right hs,
      rawA,adaptiveBelt,belt_cost d ν ht hr he,follow_exact hh]
    have hp : 0 < L := by linarith
    rw [ENNReal.inv_mul_le_iff (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top,
      ← ENNReal.ofReal_mul (sq_nonneg _)]
    apply (min_le_left _ _).trans
    apply ENNReal.ofReal_le_ofReal
    have hk : L^ν ≤ L^2 := by
      rw [← Real.rpow_two]
      exact Real.rpow_le_rpow_of_exponent_le hL hn
    refine (Real.rpow_le_rpow_of_exponent_le hs hq).trans ?_
    rw [Real.rpow_add hr,Real.rpow_neg (by positivity),Real.div_rpow hp.le hr.le,inv_div]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hk (by positivity))
    exact le_of_eq (by field_simp)
  simp [bandWt,hh]

end P23081.V3

