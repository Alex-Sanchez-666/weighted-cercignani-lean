import PartnerSpeed
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {x y a z L : ℝ}
def spikeCut (a L : ℝ) := max 2 (max (2*L^2/a) ((L^2)^2/a^2))

lemma cut_two (a L : ℝ) : 2 ≤ spikeCut a L := le_max_left _ _

lemma large_product (ha : 0 < a) (hz : spikeCut a L < z) (hx : a*z ≤ x) (hy : y ≤ L^2)
    (hp : 0 < y) :
    a*z/2 ≤ x-y ∧ log z ≤ 2*log (x/y) := by
  have hl := lt_of_le_of_lt (cut_two _ _) hz
  have hz' : 0 < z := by linarith
  have h₁ := (div_lt_iff₀ ha).mp
    ((le_max_of_le_right (le_max_left _ _)).trans_lt hz : 2*L^2/a < z)
  have h₂ := (div_lt_iff₀ (sq_pos_of_pos ha)).mp
    ((le_max_of_le_right (le_max_right _ _)).trans_lt hz : (L^2)^2/a^2 < z)
  have hs : z ≤ (x/y)^2 := by
    rw [div_pow,le_div_iff₀ (sq_pos_of_pos hp)]
    calc
      _ ≤ z*(L^2)^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le hy _) hz'.le
      _ ≤ z*(z*a^2) := mul_le_mul_of_nonneg_left h₂.le hz'.le
      _ = (a*z)^2 := by ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hx _
  have hh := log_le_log hz' hs
  rw [Real.log_pow,Nat.cast_ofNat] at hh
  exact ⟨by nlinarith,hh⟩

lemma spike_jump (ha : 0 < a) (hz : spikeCut a L < z) (hx : a*z ≤ x)
    (hp : 0 ≤ y) (hy : y ≤ L^2) :
    ENNReal.ofReal (a/4) * ENNReal.ofReal (z*log z) ≤ jump x y := by
  have hz' : 1 < z := by linarith [cut_two a L]
  have hx' : 0 < x := (mul_pos ha (zero_lt_one.trans hz')).trans_le hx
  rcases hp.eq_or_lt with h|h
  · rw [← h,jump,if_neg hx'.ne',if_pos (Or.inr rfl)]; exact le_top
  obtain ⟨hh,hl⟩ := large_product ha hz hx hy h
  have hxy : y < x := sub_pos.mp (lt_of_lt_of_le (by positivity) hh)
  rw [← ENNReal.ofReal_mul (by positivity),jump,if_neg hxy.ne',
    if_neg (not_or.mpr ⟨hx'.ne',h.ne'⟩)]
  apply ENNReal.ofReal_le_ofReal
  rw [show a/4 * (z*log z) = a*z/2 * (log z/2) by ring]
  exact mul_le_mul hh (by linarith) (by have := log_pos hz'; positivity)
    (sub_nonneg.mpr hxy.le)

end P23081.V3

