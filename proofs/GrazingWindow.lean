import CutoffWindow
open MeasureTheory Real Set Filter
namespace P23081
variable {g : R3 → ℝ} {x y : R3}
open scoped Classical NNReal ContDiff
variable {K : Kernel} {k R H D ν r t : ℝ} {w : ℝ → ℝ}

theorem grazingWidthIdentity {A c γ : ℝ} (ha : 0 < A) (hr : 0 < r) (ν : ℝ) :
    A/r*(2*π)*(r^γ*(c*(2*(A/r))^(-1-ν))) =
      (A*(2*π)*c*(2*A)^(-1-ν))*r^(γ+ν) := by
  rw [← mul_div_assoc,Real.div_rpow (by positivity) hr.le,
    show -1-ν = -(1+ν) by ring,Real.rpow_neg hr.le,div_inv_eq_mul,
    Real.rpow_add hr 1 ν,Real.rpow_one,Real.rpow_add hr γ ν]
  field_simp

theorem GrazingRegime.windowFamily (hg : GrazingRegime K ν) :
    WindowFamily K (K.γ+ν) := by
  obtain ⟨c,hc,he⟩ := hg.lower
  intro H hH
  have hh : 0 < H := by linarith
  let A := H*π
  have ha : 0 < A := by unfold A; positivity
  let D := (A*(2*π)*c*(2*A)^(-1-ν))⁻¹
  have hd : 0 < D := by unfold D; positivity
  have hw (r : ℝ) (hr : max 1 (2*A) ≤ r) : A/r ∈ Ioc 0 (1/2:ℝ) := by
    have h0 := zero_lt_one.trans_le (max_le_iff.mp hr).1
    exact ⟨by positivity,(div_le_iff₀ h0).mpr (by linarith [(max_le_iff.mp hr).2])⟩
  refine ⟨max 1 (2*A),D,fun r => A/r,hH,le_max_left _ _,hd,by fun_prop,hw,?_,?_⟩
  · intro r hr
    have h0 := zero_lt_one.trans_le (max_le_iff.mp hr).1
    exact le_of_eq (mul_div_cancel₀ A h0.ne').symm
  intro r hr t ht
  have h0 := zero_lt_one.trans_le (max_le_iff.mp hr).1
  have ht0 := (hw r hr).1.trans ht.1
  have ht' : t ≤ π/2 := by
    linarith [ht.2,(hw r hr).2,sin_pi_div_two,sin_le (by positivity : (0:ℝ) ≤ π/2)]
  have hh' : c*(2*(A/r))^(-1-ν) ≤ |folded K.b t| :=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos ht0 ht.2
      (by linarith [hg.positive] : -1-ν ≤ 0)) hc.le).trans
      ((he t ⟨ht0,ht'⟩).trans (le_abs_self _))
  rw [div_le_iff₀' (by positivity),mul_left_comm _ D]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hh' (by positivity)) (by positivity)) hd.le)
  rw [grazingWidthIdentity ha h0,← mul_assoc]
  unfold D
  rw [inv_mul_cancel₀ (by positivity),one_mul]
end P23081
