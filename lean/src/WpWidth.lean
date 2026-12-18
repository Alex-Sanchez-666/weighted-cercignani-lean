import ShrinkingLaw
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {ν p a r : ℝ}

def windowIndex (ν p a : ℝ) := 2*a - max a p*(2-ν)
def narrowCoef (p : ℝ) : ℝ := 2*2^p

lemma width_le (hp : 0 < p) (hr : 1 ≤ r) (a : ℝ) :
    min (width p r) (1/r^a) ≤ 1/r^(max a p) := by
  have hx := zero_lt_one.trans_le hr
  rcases le_total a p with h|h
  · rw [max_eq_right h]
    exact (min_le_left _ _).trans (one_div_le_one_div_of_le (by positivity)
      (Real.rpow_le_rpow hx.le (le_add_of_nonneg_left zero_le_one) hp.le))
  rw [max_eq_left h]; exact min_le_right _ _

lemma width_ge (hp : 0 < p) (hr : 1 ≤ r) (a : ℝ) :
    1/r^(max a p) ≤ narrowCoef p * min (width p r/2) (1/r^a) := by
  have hx := zero_lt_one.trans_le hr
  have hD : 1 ≤ narrowCoef p := by
    unfold narrowCoef
    exact one_le_mul_of_one_le_of_one_le (by norm_num) (Real.one_le_rpow (by norm_num) hp.le)
  rw [mul_min_of_nonneg _ _ (zero_le_one.trans hD)]
  apply le_min
  · have hh := Real.rpow_le_rpow (by positivity : 0 ≤ 1+r) (show 1+r ≤ 2*r by linarith) hp.le
    rw [Real.mul_rpow (by norm_num) hx.le] at hh

    have hi := Real.rpow_le_rpow_of_exponent_le hr (le_max_right a p)
    rw [narrowCoef,width]
    field_simp
    rw [mul_comm (r^(max a p))]
    exact hh.trans (mul_le_mul_of_nonneg_left hi (by positivity))
  apply le_trans _ (le_mul_of_one_le_left (by positivity : 0 ≤ 1/r^a) hD)
  exact one_div_le_one_div_of_le (by positivity)
    (Real.rpow_le_rpow_of_exponent_le hr (le_max_left a p))

lemma window_index_eq (hr : 0 < r) (ν p a : ℝ) :
    r^(windowIndex ν p a) = (r^a)^2 * (1/r^(max a p))^(2-ν) := by
  rw [windowIndex,Real.rpow_sub hr,Real.rpow_mul hr.le (max a p),
    one_div,Real.inv_rpow (by positivity),← Real.rpow_two (r^a),← Real.rpow_mul hr.le a 2,
    mul_comm (2:ℝ) a,div_eq_mul_inv]

lemma main_wp (hp : 0 < p) (hn : ν < 2) (hr : 1 ≤ r) (a : ℝ) :
    mainKick ν (r^a) (width p r) ≤ r^(windowIndex ν p a) ∧
    r^(windowIndex ν p a) ≤ (narrowCoef p)^(2-ν) * mainKick ν (r^a) (width p r/2) := by
  have hh := zero_lt_one.trans_le hr
  have hd := sub_pos.mpr hn
  have he : 0 < narrowCoef p := by unfold narrowCoef; positivity
  have hw : 0 < width p r := by unfold width; positivity
  rw [window_index_eq hh,mainKick,mainKick,mul_left_comm ((narrowCoef p)^(2-ν)),
    ← Real.mul_rpow he.le (by positivity)]
  exact ⟨mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
    (width_le hp hr a) hd.le) (sq_nonneg _),
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
      (width_ge hp hr a) hd.le) (sq_nonneg _)⟩

end P23081.V3

