import BeltStability
import ArcVolume
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {t ν γ : ℝ}

lemma SmallAngle.half (ht : SmallAngle t) : t ≤ π/2 :=
  (interval_front (le_refl 1) (show t ∈ Ioc (0:ℝ) 1 from ⟨ht.1,by linarith [ht.2]⟩)).2

lemma SmallAngle.sector (ht : SmallAngle t) : Ioo t (2*t) ⊆ V3.sector t :=
  fun _ hx => ⟨hx.1.le,(ht.front hx).2⟩

def beltDim (d : ℕ) := d-2+1
def densityDim (d : ℕ) := 2*d + beltDim d
def beltArea (d : ℕ) := area d * ENNReal.ofReal ((2/π)^(d-2))

lemma beltArea_pos (hd : 2 ≤ d) : 0 < beltArea d :=
  by have := area_pos hd; unfold beltArea; positivity

lemma beltArea_fin (d : ℕ) : beltArea d ≠ ⊤ :=
  ENNReal.mul_ne_top (area_fin d) ENNReal.ofReal_ne_top

lemma belt_volume (hd : 2 ≤ d) (u : Dir d) (ht : SmallAngle t) :
    beltArea d * ENNReal.ofReal (t^beltDim d) ≤ arcMeasure u (Ioo t (2*t)) := by
  refine le_trans ?_ (arcVolume_lower hd u ht.1 measurableSet_Ioo ht.sector)
  rw [Real.volume_Ioo,show 2*t-t=t by ring,beltArea,beltDim,pow_succ,mul_assoc,
    ← ENNReal.ofReal_mul (by positivity),← mul_assoc,← mul_pow,
    ENNReal.ofReal_mul (by have := ht.1; positivity)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by have := ht.1; positivity)
      (Real.mul_le_sin ht.1.le ht.half) _)) (zero_le _)) (zero_le _)

def beltFloor (d : ℕ) (ν t : ℝ) := t^(-1-ν)/(2*t)^(d-2)

lemma belt_floor_pos (d : ℕ) (ν : ℝ) (ht : SmallAngle t) : 0 < beltFloor d ν t := by
  have := ht.1; unfold beltFloor; positivity

lemma belt_lower (d : ℕ) (ν γ : ℝ) (ht : SmallAngle t) :
    LowerBand γ (beltFloor d ν t) (Ioo t (2*t)) (product γ (belt d ν t)) := by
  intro r hr x hx
  have hs := Real.sin_pos_of_mem_Ioo (front_sub (ht.front hx))
  rw [product,if_pos (ht.front hx).2,belt,strip,indicator_of_mem hx,mul_comm (beltFloor _ _ _)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact div_le_div_of_nonneg_left (by have := ht.1; positivity) (by positivity)
    (pow_le_pow_left₀ hs.le ((Real.sin_le (ht.front hx).1.le).trans hx.2.le) _)

end P23081.V3

