import BeltInverse
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

def clearFactor (d : ℕ) (c : ℝ≥0∞) := beltArea d * c / 2
def outputLimit (d : ℕ) (L t : ℝ) := L / (t^densityDim d)

variable {t L r a H₀ : ℝ} {c : ℝ≥0∞} {f : Density d}

lemma belt_excess_charge (ht : SmallAngle t) (hl : 0 < L)
    (he : 2 * beltExcess d * (ENNReal.ofReal L)⁻¹ ≤ clearFactor d c) :
    2 * excessCost d t * (ENNReal.ofReal (outputLimit d L t))⁻¹ ≤
      clearFactor d c * ENNReal.ofReal (t^beltDim d) := by
  have hp := ht.1
  have hq := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (belt_excess d ht) (zero_le 2)) (zero_le (ENNReal.ofReal L)⁻¹)).trans he
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hq (zero_le _))
  have hx : (ENNReal.ofReal (outputLimit d L t))⁻¹ =
      ENNReal.ofReal (t^(2*d)) * ENNReal.ofReal (t^beltDim d) * (ENNReal.ofReal L)⁻¹ := by
    rw [outputLimit,← ENNReal.ofReal_inv_of_pos (by positivity),inv_div,densityDim,pow_add,
      div_eq_mul_inv,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_inv_of_pos hl]
  rw [hx]; exact le_of_eq (by ring)

theorem belt_clear (hf : Gas H₀ f) (u : Dir d) (hr : 0 < r)
    (ht : SmallAngle t) (hc : c ≠ ⊤) (hl : 0 < L)
    (he : 2 * beltExcess d * (ENNReal.ofReal L)⁻¹ ≤ clearFactor d c)
    {v : Vel d} (hv : c ≤ volume (partner f v a r)) :
    clearFactor d c * ENNReal.ofReal (t^beltDim d) ≤
      mixed d (clearZone f v a r (Ioo t (2*t)) (outputLimit d L t)) := by
  have hs : clearFactor d c * ENNReal.ofReal (t^beltDim d) ≤
      arcMeasure u (Ioo t (2*t)) * c / 2 := by
    rw [clearFactor,div_eq_mul_inv,div_eq_mul_inv]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (belt_volume hf.dim u ht) (zero_le _)) (zero_le _))
    exact le_of_eq (by ring)
  exact hs.trans (hf.clear_mass u hr ht.1 ht.half measurableSet_Ioo ht.sector hc hv
    (by have := ht.1; unfold outputLimit; positivity)
    ((belt_excess_charge ht hl he).trans hs))

end P23081.V3

