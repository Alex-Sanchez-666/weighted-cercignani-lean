import BeltLevel
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {t : ℝ}

lemma belt_floor_cancel (d : ℕ) (ν : ℝ) (ht : SmallAngle t) :
    t^ν * t^beltDim d * beltFloor d ν t = ((2:ℝ)^(d-2))⁻¹ := by
  have hp := ht.1
  have he : t^ν * t^(-1-ν) = t⁻¹ := by
    rw [← Real.rpow_add hp,show ν+(-1-ν)=-1 by ring,Real.rpow_neg_one]
  rw [beltFloor,beltDim,pow_succ,mul_pow]
  calc
    _ = (t^ν*t^(-1-ν))*t * ((2:ℝ)^(d-2))⁻¹ := by field_simp
    _ = _ := by rw [he,inv_mul_cancel₀ hp.ne',one_mul]

def levelFee (d : ℕ) (c : ℝ≥0∞) (Γ a r : ℝ) :=
  clearFactor d c * spikeRate d Γ (((2:ℝ)^(d-2))⁻¹) a r

lemma level_fee_eq (d : ℕ) (ν Γ a r : ℝ) (ht : SmallAngle t) (c z : ℝ≥0∞) :
    levelFee d c Γ a r * z = ENNReal.ofReal (t^ν) *
      (clearFactor d c * ENNReal.ofReal (t^beltDim d) *
      (spikeRate d Γ (beltFloor d ν t) a r * z)) := by
  have hp := ht.1
  rw [levelFee,← belt_floor_cancel d ν ht,spikeRate,spikeRate,
    ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity)]
  ring

end P23081.V3

