import PairV3
open Real
noncomputable section
namespace P23081.V3

def coldVar (a R : ℝ) := (1-a*R^2)/(1-a)
lemma variance_control {a R : ℝ} (ha : 0 ≤ a) (hr : 1 ≤ R) (h : a*R^2 ≤ 1/2) :
    1/2 ≤ coldVar a R ∧ coldVar a R ≤ 1 ∧ (1-a)*coldVar a R + a*R^2 = 1 := by
  have b : a ≤ a*R^2 := le_mul_of_one_le_right ha (by nlinarith)
  have hc : 0 < 1-a := by linarith
  unfold coldVar
  rw [le_div_iff₀ hc,div_le_iff₀ hc,mul_div_cancel₀ _ hc.ne']
  refine ⟨?_,?_,?_⟩ <;> linarith

lemma background_log {x y i : ℝ} (hx : 0 < x) (hy : 0 < y) (hi : 0 ≤ i) :
    |log ((i+x)/(i+y))| ≤ |log (x/y)| := by
  have h (a b : ℝ) (hb : 0 < b) (hab : b ≤ a) :
      |log ((i+a)/(i+b))| ≤ |log (a/b)| := by
    have hp : 0 < i+b := by positivity
    rw [abs_of_nonneg (log_nonneg ((one_le_div hp).mpr (by linarith)))]
    exact (log_le_log (by have := hb.trans_le hab; positivity)
      ((div_le_div_iff₀ hp hb).mpr (by nlinarith))).trans (le_abs_self _)
  rcases le_total y x with e|e
  · exact h x y hy e
  simpa only [← inv_div (i+x) (i+y), ← inv_div x y, log_inv,abs_neg] using h y x hx e

lemma diff_log {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    |x-y| ≤ (x+y)*|log (x/y)| := by
  have h (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hab : b ≤ a) :
      |a-b| ≤ (a+b)*|log (a/b)| := by
    have ht := one_sub_inv_le_log_of_pos (div_pos ha hb)
    rw [inv_div] at ht
    have hh := mul_le_mul_of_nonneg_left (ht.trans (le_abs_self _)) ha.le
    rw [mul_sub,mul_one,mul_div_cancel₀ _ ha.ne'] at hh
    rw [abs_of_nonneg (sub_nonneg.mpr hab)]
    exact hh.trans (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
  rcases le_total y x with e|e
  · exact h x y hx hy e
  simpa only [abs_sub_comm y x,add_comm y x,← inv_div x y, log_inv,abs_neg] using h y x hy hx e

lemma local_cross {x y i t l : ℝ} (hx : 0 < x) (hy : 0 < y) (hi : 0 ≤ i)
    (ht : 0 ≤ t) (h : |log (x/y)| ≤ t+t^2)
    (hl : |log ((i+x)/(i+y))| ≤ l) :
    (i+x-(i+y))*log ((i+x)/(i+y)) ≤ 4*(x+y)*min (t^2) l := by
  rw [add_sub_add_left_eq_sub]
  apply le_trans (le_abs_self _)
  rw [abs_mul,mul_min_of_nonneg _ _ (by positivity)]
  have b : |x-y| ≤ x+y := abs_le.mpr (by constructor <;> linarith)
  apply le_min
  · rcases le_total t 1 with g|g
    · have ht2 : t+t^2 ≤ 2*t := by nlinarith
      apply le_trans (mul_le_mul ((diff_log hx hy).trans
        (mul_le_mul_of_nonneg_left (h.trans ht2) (by positivity)))
        ((background_log hx hy hi).trans (h.trans ht2)) (abs_nonneg _) (by positivity))
      exact le_of_eq (by ring)
    · apply le_trans (mul_le_mul b ((background_log hx hy hi).trans
        (h.trans (show t+t^2 ≤ 4*t^2 by nlinarith))) (abs_nonneg _) (by positivity))
      exact le_of_eq (by ring)
  · exact mul_le_mul (b.trans (by linarith)) hl (abs_nonneg _) (by positivity)

theorem cross_bound {x y i t u l : ℝ} (hx : 0 < x) (hy : 0 < y) (hi : 0 ≤ i)
    (ht : 0 ≤ t) (hu : 0 ≤ u) (h : |log (x/y)| ≤ t+t^2)
    (k : |log (x/y)| ≤ u+u^2) (hl : |log ((i+x)/(i+y))| ≤ l) :
    (i+x-(i+y))*log ((i+x)/(i+y)) ≤ 4*(x*min (t^2) l + y*min (u^2) l) := by
  rcases le_total (min (t^2) l) (min (u^2) l) with e|e
  · exact (local_cross hx hy hi ht h hl).trans (by nlinarith [mul_le_mul_of_nonneg_left e hy.le])
  · exact (local_cross hx hy hi hu k hl).trans (by nlinarith [mul_le_mul_of_nonneg_left e hx.le])
end P23081.V3
