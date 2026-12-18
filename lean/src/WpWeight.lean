import WpIndices
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

def windowWeight (γ ν p r : ℝ) :=
  (1+r)^(γ-wpCritical ν p) * (if wpCritical ν p < 2 then 1 else log (exp 1+r))
def wpModel (γ ν p : ℝ) :=
  if wpCritical ν p < 2 then power (γ-wpCritical ν p) else ramp (γ-wpCritical ν p) logRate

variable {ν p γ η : ℝ} {χ : ℝ → ℝ}

lemma log_shift : Comparable (fun x => log (exp 1+x)) logRate := by
  have he : 1 ≤ exp 1 := Real.one_le_exp_iff.mpr zero_le_one
  constructor
  · refine ⟨2,by norm_num,?_⟩
    filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
    have hp := zero_lt_one.trans_le hx
    apply le_trans (Real.log_le_log (by positivity) (show exp 1+x ≤ (exp 1+1)*x by
      linarith [mul_le_mul_of_nonneg_left hx (exp_pos 1).le]))
    have hi := Real.log_le_log (by positivity : 0 < exp 1+1) (show exp 1+1 ≤ exp 1 * 2 by linarith)
    rw [Real.log_mul (by positivity) (by norm_num),Real.log_exp] at hi
    rw [Real.log_mul (by positivity) hp.ne',logRate]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2),Real.log_nonneg hx]

  refine ⟨2,by norm_num,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
  have hp := zero_lt_one.trans_le hx
  have hh := Real.log_le_log (exp_pos 1) (le_add_of_nonneg_right hp.le)
  rw [Real.log_exp] at hh
  unfold logRate
  linarith [Real.log_le_log hp (le_add_of_nonneg_left (exp_pos 1).le)]

lemma Below.product {P Q T U : ℝ → ℝ} (h : Below P Q) (k : Below T U)
    (ht : ∀ᶠ x in atTop, 0 ≤ T x) (hq : ∀ᶠ x in atTop, 0 ≤ Q x) :
    Below (fun x => P x*T x) (fun x => Q x*U x) := by
  obtain ⟨C,hc,h⟩ := h
  obtain ⟨D,hd,k⟩ := k
  refine ⟨C*D,mul_pos hc hd,?_⟩
  filter_upwards [h,k,ht,hq] with x hx hy he hf
  exact (mul_le_mul hx hy he (mul_nonneg hc.le hf)).trans (le_of_eq (by ring))

theorem wp_weight (γ ν p : ℝ) : Comparable (windowWeight γ ν p) (wpModel γ ν p) := by
  by_cases ht : wpCritical ν p < 2
  · have hw : windowWeight γ ν p = fun r => (1+r)^(γ-wpCritical ν p) := by
      funext r; simp [windowWeight,ht]
    rw [hw,wpModel,if_pos ht]
    exact shiftPower _
  let q := γ-wpCritical ν p
  have h₁ : ∀ᶠ x : ℝ in atTop, 0 ≤ log (exp 1+x) := by
    filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
    exact log_nonneg (by linarith [exp_pos 1])
  have h₂ : ∀ᶠ x : ℝ in atTop, 0 ≤ logRate x :=
    (eventually_ge_atTop (1:ℝ)).mono fun _ hx => (log_rate_profile.pos _ hx).le
  have h₃ : ∀ᶠ x in atTop, 0 ≤ power q x :=
    (eventually_ge_atTop (1:ℝ)).mono fun _ hx => ((power_profile q).pos _ hx).le
  have h₄ : ∀ᶠ x : ℝ in atTop, 0 ≤ (1+x)^q := by
    filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
    positivity
  have hw : windowWeight γ ν p = fun r => (1+r)^q * log (exp 1+r) := by
    funext r; rw [windowWeight,if_neg ht]
  rw [hw,wpModel,if_neg ht]
  exact ⟨(shiftPower q).1.product log_shift.1 h₁ h₃,
    (shiftPower q).2.product log_shift.2 h₂ h₄⟩

end P23081.V3

