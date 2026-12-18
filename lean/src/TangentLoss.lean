import CoupledSuffices
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

/-- Supporting functional of the entropy production at a positive pair (x,y). -/
def supporting (x y a b : ℝ) :=
  (a-b)*log (x/y) + (x-y)*(a/x-b/y)

variable {x y a b u v : ℝ}

lemma supporting_add (x y a b c d : ℝ) :
    supporting x y (a+c) (b+d) = supporting x y a b + supporting x y c d := by
  unfold supporting; ring

lemma supporting_scale (x y a b c : ℝ) :
    supporting x y (c*a) (c*b) = c * supporting x y a b := by
  unfold supporting; ring

lemma supporting_self (hx : 0 < x) (hy : 0 < y) :
    supporting x y x y = (x-y)*log (x/y) := by
  simp [supporting,hx.ne',hy.ne']

lemma supporting_reversal (x y a b : ℝ) : supporting x y a b = supporting y x b a := by
  rw [supporting,supporting,show y/x = (x/y)⁻¹ by rw [inv_div],log_inv]; ring

lemma tangent_log (hx : 0 < x) (hy : 0 < y) (ha : 0 < a) (hb : 0 < b) :
    a * log (x/y) + a - b*x/y ≤ a * log (a/b) := by
  have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos
    (by positivity : 0 < (x/y)/(a/b))) ha.le
  rw [Real.log_div (by positivity) (by positivity),mul_sub,mul_sub,mul_one,
    show a * (x/y/(a/b)) = b*x/y by field_simp] at h
  linarith

lemma supporting_upper (hx : 0 < x) (hy : 0 < y) (ha : 0 < a) (hb : 0 < b) :
    supporting x y a b ≤ (a-b)*log (a/b) := by
  have h := tangent_log hx hy ha hb
  have g := tangent_log hy hx hb ha
  rw [show y/x = (x/y)⁻¹ by rw [inv_div],show b/a = (a/b)⁻¹ by rw [inv_div],
    Real.log_inv,Real.log_inv] at g
  rw [supporting,show (x-y)*(a/x-b/y) = a-b*x/y+b-a*y/x by field_simp;ring]
  linarith

lemma supporting_falling (hy : 0 < y) (hxy : y ≤ x) (ha : 0 ≤ a) (hab : a ≤ b) :
    supporting x y a b ≤ 0 := by
  have ht := log_nonneg ((one_le_div hy).mpr hxy)
  have hr : a/x ≤ b/y :=
    (div_le_div_of_nonneg_left ha hy hxy).trans (div_le_div_of_nonneg_right hab hy.le)
  exact add_nonpos (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hab) ht)
    (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hxy) (sub_nonpos.mpr hr))

end P23081.V3

