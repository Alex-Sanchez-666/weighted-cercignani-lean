import VariationRegularity
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {κ a b : ℝ} {g : ℝ → ℝ}

lemma witness_poly (h : SphereWitness κ a b g) (n : ℕ) :
    ∃ C : ℝ, ∀ e : ℝ, |e| ≤ 1 →
      Integrable (fun x : R3 => ‖x‖^n * |density g e x|) ∧
        (∫ x : R3, ‖x‖^n * |density g e x|) ≤ C := by
  simpa only [norm_iteratedFDeriv_zero, Real.rpow_one, Real.norm_eq_abs] using
    witness_sobolev h (le_refl (1:ℝ)) n 0

theorem witness_moments (h : SphereWitness κ a b g) {p : ℝ} (hp : 0 ≤ p) :
    ∃ C : ℝ, ∀ e : ℝ, |e| ≤ 1 →
      Integrable (fun x : R3 => ‖x‖^p * |density g e x|) ∧
        (∫ x : R3, ‖x‖^p * |density g e x|) ≤ C := by
  obtain ⟨A,hA⟩ := witness_poly h 0
  obtain ⟨B,hB⟩ := witness_poly h ⌈p⌉₊
  refine ⟨A+B,fun e he => ?_⟩
  obtain ⟨ha,ha'⟩ := hA e he
  obtain ⟨hb,hb'⟩ := hB e he
  have hm : Continuous (density g e) := by
    rw [← show ⇑(schwartzDensity h.1 h.2.1 e) = density g e from
      funext (schwartzDensityApply h.1 h.2.1 e)]
    exact (schwartzDensity h.1 h.2.1 e).continuous
  have hi := integrateBetween ((measurable_id.norm.pow_const p).mul hm.measurable.abs)
    (ha.add hb) (ae_of_all _ fun x => by
      simp only [Pi.add_apply,id_eq,Icc,mem_setOf_eq,pow_zero,← add_mul]
      refine ⟨by positivity,mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)⟩
      rcases le_total ‖x‖ 1 with hx|hx
      · exact (Real.rpow_le_one (norm_nonneg _) hx hp).trans
          (le_add_of_nonneg_right (by positivity))
      have hs := Real.rpow_le_rpow_of_exponent_le hx (Nat.le_ceil p)
      rw [Real.rpow_natCast] at hs
      exact hs.trans (le_add_of_nonneg_left zero_le_one))
  refine ⟨hi.1,hi.2.2.trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add ha hb]
  exact add_le_add ha' hb'

end P23081.V3

