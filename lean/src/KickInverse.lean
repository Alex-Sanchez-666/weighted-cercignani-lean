import TwoRegimes
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {x y v w z σ : Vel d} {c : ℝ}

def kickVec (σ x : Vel d) := x - ‖x‖ • σ

lemma kick_distance (hc : c < 1) (hx : 0 < ‖x‖) (hy : ‖y‖ ≤ ‖x‖)
    (hk : ⟪x,σ⟫ ≤ c*‖x‖) :
    ‖x‖-‖y‖ ≤ (1-c)⁻¹ * ‖kickVec σ x - kickVec σ y‖ := by
  have real_inner_le_norm_mul_norm (x y : Vel d) : ⟪x,y⟫ ≤ ‖x‖*‖y‖ :=
    (le_abs_self _).trans (abs_real_inner_le_norm _ _)
  have h₁ := real_inner_le_norm_mul_norm x (kickVec σ x - kickVec σ y)
  simp only [kickVec,inner_sub_right,real_inner_self_eq_norm_sq,real_inner_smul_right] at h₁
  rw [← div_eq_inv_mul,le_div_iff₀ (by linarith)]
  apply le_of_mul_le_mul_left _ hx
  have h₂ := mul_le_mul_of_nonneg_left hk (sub_nonneg.mpr hy)
  unfold kickVec
  nlinarith only [h₁,h₂,real_inner_le_norm_mul_norm x y]

lemma kick_inverse (hc : c < 1) (hs : ‖σ‖ = 1)
    (hx : 0 < ‖x‖) (hy : 0 < ‖y‖)
    (ha : ⟪x,σ⟫ ≤ c*‖x‖) (hb : ⟪y,σ⟫ ≤ c*‖y‖) :
    ‖x-y‖ ≤ (1+(1-c)⁻¹)*‖kickVec σ x - kickVec σ y‖ := by
  have h : |‖x‖-‖y‖| ≤ (1-c)⁻¹ * ‖kickVec σ x - kickVec σ y‖ := by
    rcases le_total ‖y‖ ‖x‖ with h|h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      exact kick_distance hc hx h ha
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h),norm_sub_rev]
    exact kick_distance hc hy h hb
  have he : x-y = (kickVec σ x-kickVec σ y)+(‖x‖-‖y‖) • σ := by
    unfold kickVec; module
  rw [he,add_mul,one_mul]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [norm_smul,hs,mul_one,Real.norm_eq_abs]
  exact h

lemma output_inverse (hc : c < 1) (hs : ‖σ‖ = 1)
    (hw : 0 < ‖v-w‖) (hz : 0 < ‖v-z‖)
    (ha : ⟪v-w,σ⟫ ≤ c*‖v-w‖) (hb : ⟪v-z,σ⟫ ≤ c*‖v-z‖) :
    dist w z ≤ ((1+(1-c)⁻¹)*2)*dist (out v w σ) (out v z σ) := by
  have hh := kick_inverse hc hs hw hz ha hb
  have he : kickVec σ (v-w) - kickVec σ (v-z) = (2:ℝ) • (out v z σ - out v w σ) := by
    unfold kickVec out; module
  rw [he,show v-w-(v-z) = z-w by abel,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ)≤2),
    norm_sub_rev z w,norm_sub_rev (out _ _ _)] at hh
  rw [dist_eq_norm,dist_eq_norm,mul_assoc]
  exact hh

end P23081.V3

