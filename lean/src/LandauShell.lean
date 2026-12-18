import ColdBound
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {γ H₀ D₀ R : ℝ}

theorem land_cap (hd : 2 ≤ d) (γ H₀ D₀ : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ᶠ R in atTop,
      ENNReal.ofReal (power γ R) * landSup d γ H₀ D₀ R ≤ C := by
  haveI : NeZero d := ⟨by omega⟩
  rcases le_or_gt 0 γ with hg|hg
  swap
  · refine ⟨d,by finiteness,?_⟩
    filter_upwards [eventually_ge_atTop (1:ℝ)] with R hR
    exact (mul_le_of_le_one_left (zero_le _) (ENNReal.ofReal_le_one.mpr
      (Real.rpow_le_one_of_one_le_of_nonpos hR hg.le))).trans (landSup_le _ _ _ _ _)
  obtain ⟨C,hC,hc⟩ := uniform hd H₀ γ zero_lt_one
  have hfin : iceMass d ≠ ⊤ := iceMass_fin
  refine ⟨8*(C*ENNReal.ofReal D₀)+iceMass d,by finiteness,?_⟩
  filter_upwards [eventually_ge_atTop (3:ℝ),freeze_power γ] with R hR hz
  have hw (s : ℝ) (hs : R ≤ s) : power γ R ≤ bracket γ s := by
    rw [power,bracket_repr]
    exact Real.rpow_le_rpow (by linarith) (hs.trans
      (Real.le_sqrt_of_sq_le (by linarith))) hg
  have hr : 0 < power γ R := (power_profile γ).pos _ (by linarith)
  rw [landSup,ENNReal.mul_iSup]
  refine iSup_le fun f => ?_
  rw [ENNReal.mul_iSup]
  refine iSup_le fun hf => ?_
  rw [ENNReal.mul_iSup]
  refine iSup_le fun hb => ?_
  have he := hc (γ:=γ) (ν:=2) (δ:=1) hf ⟨hg,le_rfl⟩ ⟨by norm_num,le_rfl⟩
    (by linarith) ⟨zero_lt_one,le_rfl⟩
  rw [add_sub_cancel_right,grazingD,if_neg (lt_irrefl _)] at he
  refine (mul_le_mul_of_nonneg_left (energy_split hR hr hw f hf.meas
    (bracket_radial γ).meas) (zero_le _)).trans ?_
  rw [mul_add,← mul_assoc,← ENNReal.ofReal_mul hr.le,mul_div_cancel₀ _ hr.ne']
  norm_num only [ENNReal.ofReal_ofNat]
  exact add_le_add (mul_le_mul_of_nonneg_left
    (he.trans (mul_le_mul_of_nonneg_left hb (zero_le _))) (zero_le _))
    ((mul_le_mul_of_nonneg_left (cold_bound (by linarith) d) (zero_le _)).trans
      (by rw [← mul_assoc]; exact mul_le_of_le_one_left (zero_le _) hz))

theorem landau_shell (hd : 2 ≤ d) (hg : -(d:ℝ) < γ) (h₀ : 0 < H₀) (hp : 0 < D₀) :
    Comparable (landCeiling d γ H₀ D₀) (remaining (power γ)) := by
  refine ⟨?_,land_lower hd hg h₀ hp⟩
  obtain ⟨C,hC,h⟩ := land_cap hd γ H₀ D₀
  refine ⟨d+C.toReal+1,by positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop (1:ℝ)] with R hR hr
  have hs := (power_profile γ).pos _ hr
  have hx := ENNReal.toReal_mono hC hR
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hs.le] at hx
  have hy := ENNReal.toReal_mono (by finiteness) (landSup_le d γ H₀ D₀ R)
  rw [ENNReal.toReal_natCast] at hy
  rw [landCeiling,remaining,← mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith

end P23081.V3

