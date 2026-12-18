import PowerAngular
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {ν s : ℝ} {F b : ℝ → ℝ}

lemma KickShape.large_rate (h : KickShape F) (hn : 0 < ν) (hs : 1 ≤ s) :
    ∀ θ ∈ front, F (s*θ) ≤ ((1+2/ν)*(π/2)^ν)*s^ν := by
  intro θ hx
  have hp := hx.1
  have ht := zero_lt_one.trans_le hs
  have he : 1 ≤ (1+2/ν)*(π/2)^ν := one_le_mul_of_one_le_of_one_le
    (le_add_of_nonneg_right (by positivity)) (Real.one_le_rpow front_interval hn.le)
  rcases le_total (s*θ) 1 with hy|hy
  · exact (h.upper _).trans ((pow_le_one₀ (by positivity) hy).trans
      (one_le_mul_of_one_le_of_one_le he (Real.one_le_rpow hs hn.le)))
  apply (h.large _ hy ν hn).trans
  rw [mul_assoc,← Real.mul_rpow (by positivity) ht.le,mul_comm (π/2)]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
    (mul_le_mul_of_nonneg_left hx.2 ht.le) hn.le) (by positivity)

lemma main_full {u : ℝ} (hs : 0 < s) (hu : 1/s ≤ u) :
    mainKick ν s u = s^ν := by
  rw [mainKick,min_eq_right hu,one_div,Real.inv_rpow hs.le,← Real.rpow_neg hs.le,
    ← Real.rpow_two s,← Real.rpow_add hs,show (2:ℝ) + -(2-ν) = ν by ring]

theorem PowerAngular.measured (h : PowerAngular d b ν) (hn : 0 < ν) (hf : KickShape F) :
    Comparable (angularValue (beta d b) F) (power ν) := by
  obtain ⟨u,c,C,hu,hu',hc,hC,hcomp⟩ := h.near
  have hv := h.range.2
  have hh := h.toAngular
  have hk := kick_coef_pos hn hv
  have hm := hh.mass_strict
  have hl : ∀ᶠ s : ℝ in atTop, 1 ≤ s ∧ 1/s ≤ u := by
    filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (1/u)] with s hs hs'
    exact ⟨hs,by rw [div_le_iff₀ (by linarith)]; linarith [(div_le_iff₀ hu).mp hs']⟩
  constructor
  · let T := (1+2/ν)*(π/2)^ν
    have ht : 0 < T := by unfold T; positivity
    refine ⟨C*kickCoef ν + (T/u^2)*secondMass d b,by positivity,?_⟩
    filter_upwards [hl] with s hs
    have hp := zero_lt_one.trans_le hs.1
    have hi := (hf.truncated_bound hn hv hp hu.le).2
    rw [main_full hp hs.2] at hi
    apply (compare_high hf hh s hu hu' hv (fun θ hx => (hcomp θ hx).2)
      (show 0 ≤ T*s^ν by positivity) (hf.large_rate hn hs.1)).trans
    rw [power,add_mul,mul_assoc C]
    exact add_le_add (mul_le_mul_of_nonneg_left hi hC.le) (le_of_eq (by ring))
  have hd := sub_pos.mpr hv
  refine ⟨(2*(2-ν))/c,by positivity,?_⟩
  filter_upwards [hl] with s hs
  have hp := zero_lt_one.trans_le hs.1
  have hi := (hf.truncated_bound hn hv hp hu.le).1
  rw [main_full hp hs.2] at hi
  have hj := compare_low hf hh s hu.le hu' hv (fun θ hx => (hcomp θ hx).1)
  rw [power,div_mul_eq_mul_div,le_div_iff₀ hc]
  linarith only [mul_le_mul_of_nonneg_left hi hc.le,
    mul_le_mul_of_nonneg_left hj (show 0 ≤ 2*(2-ν) by positivity)]

end P23081.V3

