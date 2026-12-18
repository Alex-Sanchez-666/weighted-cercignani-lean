import SmallAngularCost
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {ν s u t : ℝ} {F : ℝ → ℝ}

lemma split_Ioc {f : ℝ → ℝ} (hf : IntegrableOn f (Ioc 0 u)) (ht : 0 ≤ t) (hu : t ≤ u) :
    ∫ x in Ioc 0 u, f x = (∫ x in Ioc 0 t, f x) + ∫ x in Ioc t u, f x := by
  conv_lhs => rw [← Ioc_union_Ioc_eq_Ioc ht hu]
  exact setIntegral_union (disjoint_left.mpr (fun x hx hy => hy.1.not_ge hx.2))
    measurableSet_Ioc (hf.mono_set (Ioc_subset_Ioc_right hu)) (hf.mono_set
      (Ioc_subset_Ioc_left ht))

lemma KickShape.model_mono (h : KickShape F) (hn : ν < 2) (s : ℝ)
    (hu : 0 ≤ u) (ht : t ≤ u) : modelCost F ν s t ≤ modelCost F ν s u :=
  setIntegral_mono_set (h.singular_int hn s hu)
    ((ae_restrict_mem measurableSet_Ioc).mono (fun _ hx => h.singular_pos ν s hx.1))
    (Eventually.of_forall (fun _ hx => Ioc_subset_Ioc_right ht hx))

lemma unit_low (ν : ℝ) (hs : 0 < s) :
    lowCost ν s (1/s) = s^ν/(2-ν) := by
  rw [lowCost,← mul_div_assoc,one_div,Real.inv_rpow hs.le,← Real.rpow_neg hs.le,
    ← Real.rpow_two s,← Real.rpow_add hs,show (2:ℝ) + -(2-ν) = ν by ring]

def highCoef (ν : ℝ) := (1+2/(ν/2))/(ν/2)

lemma high_coef_pos (hn : 0 < ν) : 0 < highCoef ν := by
  unfold highCoef; positivity

lemma KickShape.high_bound (h : KickShape F) (hn : 0 < ν) (hv : ν < 2)
    (hs : 0 < s) (hu : 0 ≤ u) :
    (∫ x in Ioc (1/s) u, singularPart F ν s x) ≤ highCoef ν * s^ν := by
  let q := ν/2
  have hq : 0 < q := half_pos hn
  have hi := integrableOn_Ioi_rpow_of_lt (show -1-q < -1 by linarith)
    (show 0 < 1/s by positivity)
  have hj := hi.const_mul ((1+2/q)*s^q)
  have ht : 0 ≤ 1/s := by positivity
  refine le_trans (setIntegral_mono_on
    ((h.singular_int hv s hu).mono_set (Ioc_subset_Ioc_left ht))
    (IntegrableOn.mono_set hj Ioc_subset_Ioi_self) measurableSet_Ioc ?_) ?_
  · intro x hx
    have hp := ht.trans_lt hx.1
    have hb := h.large (s*x) (by rw [mul_comm]; exact ((div_lt_iff₀ hs).mp hx.1).le) q hq
    apply le_trans (mul_le_mul_of_nonneg_left hb
      (show 0 ≤ x^(-1-ν) by positivity))
    rw [Real.mul_rpow hs.le hp.le,← mul_assoc (1+2/q),mul_left_comm (x^(-1-ν)),
      ← Real.rpow_add hp,show -1-ν+q = -1-q by unfold q; ring]
  apply le_trans (setIntegral_mono_set hj ?_ (Eventually.of_forall
    (fun _ hx => Ioc_subset_Ioi_self hx)))
  · rw [integral_const_mul,integral_Ioi_rpow_of_lt (by linarith) (by positivity),
      show -1-q+1 = -q by ring,one_div,Real.inv_rpow hs.le,Real.rpow_neg hs.le,inv_inv]
    have he : s^ν = s^q*s^q := by rw [← Real.rpow_add hs,show q+q=ν by unfold q;ring]
    rw [he]
    change _ ≤ ((1+2/q)/q)*(s^q*s^q)
    exact le_of_eq (by field_simp)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have : 0 < x := ht.trans_lt hx
  positivity

end P23081.V3

