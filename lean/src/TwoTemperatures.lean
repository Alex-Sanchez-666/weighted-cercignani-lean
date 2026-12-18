import RadialCriterion
import MixtureV3
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}
/-- t is the inverse standard deviation of the cold component. -/
structure TwoHeat (a R t : ℝ) : Prop where
  mass : a ∈ Ioo (0:ℝ) 1
  radius : 1 ≤ R
  scale : 1 ≤ log R
  log_mass : -4 * log R ≤ log a
  cold : 1 ≤ t ∧ t ≤ 2

def twoMix (a R t : ℝ) : Vel d → ℝ :=
  (1-a) • cool t + a • cool R⁻¹

def heatConstant (d : ℕ) := 5 + (d:ℝ) * (1 + log 2 + log (2*π))
def heatSize (R : ℝ) (p : Phase d) := 1 + (R⁻¹*‖p.1‖)^2 + ‖p.2‖^2

variable {a R t : ℝ}

lemma TwoHeat.warm (h : TwoHeat a R t) : 0 < R := zero_lt_one.trans_le h.radius
lemma TwoHeat.positive (h : TwoHeat a R t) : 0 < t := zero_lt_one.trans_le h.cold.1

lemma TwoHeat.pos (h : TwoHeat a R t) (x : Vel d) : 0 < twoMix a R t x :=
  add_pos (mul_pos (sub_pos.mpr h.mass.2) (cool_pos h.positive _))
    (mul_pos h.mass.1 (cool_pos (inv_pos.mpr h.warm) _))

@[fun_prop] lemma twoMix_cont (a R t : ℝ) : Continuous (twoMix (d:=d) a R t) := by
  change Continuous (fun x : Vel d => (1-a)*cool t x + a*cool R⁻¹ x)
  fun_prop

lemma TwoHeat.bound (h : TwoHeat a R t) (x : Vel d) : twoMix a R t x ≤ 2^d := by
  have hh (s : ℝ) (hs : 0 < s) (hk : s ≤ 2) : cool s x ≤ 2^d :=
    (mul_le_of_le_one_right (pow_nonneg hs.le _) (maxwell_one _)).trans
      (pow_le_pow_left₀ hs.le hk d)
  apply le_trans (add_le_add (mul_le_mul_of_nonneg_left (hh t h.positive h.cold.2)
    (sub_pos.mpr h.mass.2).le) (mul_le_mul_of_nonneg_left
      (hh _ (inv_pos.mpr h.warm) ((inv_le_one_of_one_le₀ h.radius).trans (by norm_num))) h.mass.1.le))
  exact le_of_eq (by ring)

lemma heat_const (d : ℕ) : 5 ≤ heatConstant d := by
  have hl := log_nonneg (by norm_num : (1:ℝ) ≤ 2)
  have hh := log_nonneg (show 1 ≤ 2*π by linarith [front_interval])
  unfold heatConstant
  exact le_add_of_nonneg_right (by positivity)

lemma TwoHeat.log_compare (h : TwoHeat a R t) (x y : Vel d) :
    log (twoMix a R t x / twoMix a R t y) ≤
      heatConstant d * log R + (R⁻¹ * ‖y‖)^2/2 := by
  have ha := h.mass.1
  have hz := inv_pos.mpr h.warm
  have hh : a * cool R⁻¹ y ≤ twoMix a R t y :=
    le_add_of_nonneg_left (mul_pos (sub_pos.mpr h.mass.2) (cool_pos h.positive _)).le
  have hu := Real.log_le_log (h.pos x) (h.bound x)
  have hl := Real.log_le_log (mul_pos ha (cool_pos hz y)) hh
  rw [Real.log_pow] at hu
  rw [Real.log_mul ha.ne' (cool_pos hz y).ne',cool_log hz,Real.log_inv] at hl
  rw [Real.log_div (h.pos x).ne' (h.pos y).ne',mul_pow]
  have hi := log_nonneg (show 1 ≤ 2*π by linarith [front_interval])
  have hj := log_nonneg (by norm_num : (1:ℝ) ≤ 2)
  have hk := mul_le_mul_of_nonneg_left h.scale
    (by unfold heatConstant; nlinarith [Nat.cast_nonneg (α:=ℝ) d] : 0 ≤ heatConstant d - d - 4)
  unfold heatConstant at *
  linarith [h.log_mass,mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) hi]
end P23081.V3

