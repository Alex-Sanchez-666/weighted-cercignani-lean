import TangentLoss
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {x y a b z : ℝ}

lemma supporting_cap (hy : 0 < y) (hxy : y ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    supporting x y a b ≤ a * (2 * log (x/y)) := by
  have hx := hy.trans_le hxy
  have ht := Real.log_nonneg ((one_le_div hy).mpr hxy)
  have he := Real.one_sub_inv_le_log_of_pos (div_pos hx hy)
  rw [inv_div] at he
  have hh := mul_le_mul_of_nonneg_left he ha
  rw [show a * (1-y/x) = (x-y)*(a/x) by field_simp] at hh
  rw [supporting,show a * (2 * log (x/y)) = a*log (x/y) + a*log (x/y) by ring]
  refine add_le_add (mul_le_mul_of_nonneg_right (sub_le_self _ hb) ht) ?_
  exact (mul_le_mul_of_nonneg_left
    (sub_le_self _ (div_nonneg hb hy.le)) (sub_nonneg.mpr hxy)).trans hh

lemma supporting_local (hx : 0 < x) (hy : 0 < y) (ha : 0 < a) (hb : 0 < b) (h : b ≤ a) :
    supporting x y a b ≤ a * (log (a/b))^2 ∧
    supporting x y a b ≤ a * log (a/b) := by
  have ht := log_nonneg ((one_le_div hb).mpr h)
  have hh := supporting_upper hx hy ha hb
  refine ⟨hh.trans ?_,hh.trans (mul_le_mul_of_nonneg_right (sub_le_self _ hb.le) ht)⟩
  have hr := Real.one_sub_inv_le_log_of_pos (div_pos ha hb)
  rw [inv_div] at hr
  rw [sq,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ ht
  convert mul_le_mul_of_nonneg_left hr ha.le using 1
  field_simp

lemma supporting_small {K : ℝ} (hy : 0 < y) (hxy : y ≤ x) (ha : 0 < a) (hb : 0 < b)
    (hz : 0 ≤ z) (hk : 1 ≤ K)
    (hu : log (a/b) ≤ K * (z + z^2)) :
    supporting x y a b ≤ a * (4*K^2*z^2) := by
  rcases le_total a b with h|h
  · exact (supporting_falling hy hxy ha.le h).trans (by positivity)
  obtain ⟨hs,hl⟩ := supporting_local (hy.trans_le hxy) hy ha hb h
  rcases le_total z 1 with ht|ht
  · apply hs.trans
    apply mul_le_mul_of_nonneg_left _ ha.le
    have he := hu.trans (show K * (z + z^2) ≤ 2*K*z by
      nlinarith [mul_nonneg (show 0 ≤ K by linarith) (show 0 ≤ z-z^2 by nlinarith)])
    rw [show 4*K^2*z^2 = (2*K*z)^2 by ring]
    exact pow_le_pow_left₀ (log_nonneg ((one_le_div hb).mpr h)) he _
  apply hl.trans
  apply mul_le_mul_of_nonneg_left (hu.trans _) ha.le
  have he : z + z^2 ≤ 2*z^2 := by nlinarith
  refine (mul_le_mul_of_nonneg_left he (by linarith : 0 ≤ K)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg z)

end P23081.V3

