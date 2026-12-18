import RungCosts
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {x y c C : ℝ≥0∞} {W P e t A D E : ℝ}

lemma compare_tilt (hc : 0 < c) (hf : c ≠ ⊤) (hC : C ≠ ⊤)
    (hw : 0 < W) (hp : 0 < P) (hd : 1 ≤ D) (ha : 0 < A) (hb : 1 ≤ E)
    (he : 0 < e) (ht : 0 < t) (h : c*x ≤ y)
    (hl : ENNReal.ofReal (W*t^2) * ENNReal.ofReal e ≤ ENNReal.ofReal (9*D) * x)
    (hu : y ≤ C * ENNReal.ofReal (t^2) *
      (ENNReal.ofReal (E*P) * ENNReal.ofReal (A*e))) :
    W ≤ ((9*D)*(C.toReal+1)*E*A/c.toReal)*P := by
  have hn := ENNReal.toReal_pos hc.ne' hf
  have hd' := zero_lt_one.trans_le hd
  have hb' := zero_lt_one.trans_le hb
  have hz : C ≤ ENNReal.ofReal (C.toReal+1) :=
    (ENNReal.ofReal_toReal hC).symm.le.trans (ENNReal.ofReal_le_ofReal (by linarith))
  have hm := (mul_le_mul_of_nonneg_left hl (zero_le c)).trans
    ((mul_left_comm c _ x).le.trans (mul_le_mul_of_nonneg_left (h.trans (hu.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hz (zero_le _)) (zero_le _)))) (zero_le _)))
  rw [← ENNReal.ofReal_toReal hf,← ENNReal.ofReal_mul (by positivity : 0 ≤ W*t^2),
    ← ENNReal.ofReal_mul hn.le,← ENNReal.ofReal_mul (by positivity : 0 ≤ E*P),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ C.toReal+1),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ (C.toReal+1)*t^2),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ 9*D)] at hm
  have hz' := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hm
  rw [div_mul_eq_mul_div,le_div_iff₀ hn]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < t^2*e)
  linarith only [hz']

end P23081.V3

