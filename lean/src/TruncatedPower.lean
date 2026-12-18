import LargeAngularCost
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {ν s u : ℝ} {F : ℝ → ℝ}

def mainKick (ν s u : ℝ) := s^2 * (min u (1/s))^(2-ν)
def kickCoef (ν : ℝ) := 1/(2-ν) + highCoef ν

lemma kick_coef_pos (hn : 0 < ν) (hv : ν < 2) : 0 < kickCoef ν :=
  add_pos (div_pos zero_lt_one (sub_pos.mpr hv)) (high_coef_pos hn)

lemma KickShape.truncated_bound (h : KickShape F) (hn : 0 < ν) (hv : ν < 2)
    (hs : 0 < s) (hu : 0 ≤ u) :
    mainKick ν s u ≤ (2*(2-ν))*modelCost F ν s u ∧
    modelCost F ν s u ≤ kickCoef ν * mainKick ν s u := by
  have hd := sub_pos.mpr hv
  have hp : 0 ≤ 1/s := by positivity
  constructor
  · have hi := (h.low_lower hv hs (le_min hu hp) (min_le_right _ _)).trans
      (mul_le_mul_of_nonneg_left (h.model_mono hv s hu (min_le_left _ _)) (by norm_num))
    rw [lowCost,← mul_div_assoc,div_le_iff₀ hd] at hi
    unfold mainKick; linarith

  rcases le_total u (1/s) with hl|hl
  · apply (h.low_upper hv s hu).trans
    rw [mainKick,min_eq_left hl,lowCost,← mul_div_assoc,kickCoef,add_mul]
    apply le_add_of_le_of_nonneg
    · exact le_of_eq (by ring)
    exact mul_nonneg (high_coef_pos hn).le (by positivity)
  have he : mainKick ν s u = s^ν := by
    rw [mainKick,min_eq_right hl,one_div,Real.inv_rpow hs.le,← Real.rpow_neg hs.le,
      ← Real.rpow_two s,← Real.rpow_add hs,show (2:ℝ) + -(2-ν) = ν by ring]
  rw [modelCost,split_Ioc (h.singular_int hv s hu) hp hl,he,kickCoef,add_mul]
  apply add_le_add _ (h.high_bound hn hv hs hu)
  exact (h.low_upper hv s hp).trans (by rw [unit_low ν hs]; exact le_of_eq (by ring))

end P23081.V3

