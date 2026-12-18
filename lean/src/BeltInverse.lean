import BeltVolume
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {t : ℝ}

lemma inverse_small (ht : SmallAngle t) :
    (inverseConst t : ℝ≥0∞) * ENNReal.ofReal (t^2) ≤ ENNReal.ofReal ((1+π^2)*2) := by
  have hp := ht.1
  have hs : t / π ≤ sin (t/2) := by
    convert Real.mul_le_sin (by linarith : 0 ≤ t/2) (by linarith [ht.half]) using 1
    ring
  have hs' := pow_le_pow_left₀ (by positivity : 0 ≤ t/π) hs 2
  have he : (t/π)^2 ≤ 1 - cos t := by
    have hi := Real.cos_two_mul' (t/2)
    rw [show 2*(t/2) = t by ring] at hi
    nlinarith [Real.sin_sq_add_cos_sq (t/2)]
  have hc : 0 < 1 - cos t := lt_of_lt_of_le (by positivity) he
  have hb : (1-cos t)⁻¹ * t^2 ≤ π^2 := by
    rw [div_pow,div_le_iff₀ (by positivity)] at he
    rw [← div_eq_inv_mul,div_le_iff₀ hc,mul_comm]
    exact he
  rw [← ENNReal.ofReal_coe_nnreal,inverseConst,Real.coe_toNNReal _ (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  nlinarith [pow_le_one₀ hp.le (by linarith [ht.2] : t ≤ 1) (n:=2)]

def beltExcess (d : ℕ) := ENNReal.ofReal ((1+π^2)*2)^d * surf d univ

lemma belt_excess (d : ℕ) (ht : SmallAngle t) :
    excessCost d t * ENNReal.ofReal (t^(2*d)) ≤ beltExcess d := by
  rw [excessCost,beltExcess,mul_right_comm,pow_mul,ENNReal.ofReal_pow (sq_nonneg _),← mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (zero_le _) (inverse_small ht) _)
    (zero_le _)

end P23081.V3

