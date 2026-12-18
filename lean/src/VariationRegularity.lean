import MainVariations
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {κ a b p : ℝ} {g : ℝ → ℝ}

def orderField (g : ℝ → ℝ) (e p : ℝ) (n : ℕ) (x : R3) :=
  ‖iteratedFDeriv ℝ n (density g e) x‖ ^ p

lemma witness_decay (h : SphereWitness κ a b g) (hp : 1 ≤ p) (k n : ℕ) :
    ∃ C : ℝ, ∀ e : ℝ, |e| ≤ 1 → ∀ x : R3, ‖x‖^k * ‖orderField g e p n x‖ ≤ C := by
  obtain ⟨A,hA⟩ := schwartzUniform h.1 h.2.1 0 n
  obtain ⟨B,hB⟩ := schwartzUniform h.1 h.2.1 k n
  refine ⟨B * (max 1 A)^(p-1),?_⟩
  intro e he x
  let r := ‖iteratedFDeriv ℝ n (density g e) x‖
  have hr : 0 ≤ r := norm_nonneg _
  have hl : r ≤ A := by simpa only [pow_zero,one_mul] using hA e he x
  have hu : ‖x‖^k * r ≤ B := hB e he x
  have hi : r^p = r * r^(p-1) := by
    rcases hr.eq_or_lt with hr|hr
    · rw [← hr,Real.zero_rpow (by linarith : p ≠ 0),zero_mul]
    rw [Real.rpow_sub hr,Real.rpow_one,mul_div_cancel₀ _ hr.ne']
  change ‖x‖^k * ‖r^p‖ ≤ _
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),hi,← mul_assoc]
  exact mul_le_mul hu (Real.rpow_le_rpow hr (hl.trans (le_max_right _ _)) (by linarith))
    (by positivity) ((by positivity : 0 ≤ ‖x‖^k * r).trans hu)

theorem witness_sobolev (h : SphereWitness κ a b g) (hp : 1 ≤ p) (k n : ℕ) :
    ∃ C : ℝ, ∀ e : ℝ, |e| ≤ 1 →
      Integrable (fun x : R3 => ‖x‖^k * ‖iteratedFDeriv ℝ n (density g e) x‖^p) ∧
      (∫ x : R3, ‖x‖^k * ‖iteratedFDeriv ℝ n (density g e) x‖^p) ≤ C := by
  let μ : Measure R3 := volume
  obtain ⟨A,hA⟩ := witness_decay h hp 0 n
  obtain ⟨B,hB⟩ := witness_decay h hp (k+μ.integrablePower) n
  refine ⟨2 ^ μ.integrablePower *
    (∫ x : R3, (1 + ‖x‖)^(-(μ.integrablePower:ℝ)) ∂μ) * (A+B),?_⟩
  intro e he
  have hl (x) : ‖orderField g e p n x‖ ≤ A := by simpa using hA e he x
  have hu := hB e he
  have hc : Continuous (iteratedFDeriv ℝ n (density g e)) := by
    have heq : density g e = ⇑(schwartzDensity h.1 h.2.1 e) :=
      (funext (schwartzDensityApply h.1 h.2.1 e)).symm
    rw [heq]
    exact ((schwartzDensity h.1 h.2.1 e).smooth ⊤).continuous_iteratedFDeriv (mod_cast le_top)
  have hm : AEStronglyMeasurable (orderField g e p n) μ :=
    (hc.norm.measurable.pow_const _).aestronglyMeasurable
  have hh := SchwartzMap.integrable_of_le_of_pow_mul_le (k:=k) hl hu hm
  have hb := SchwartzMap.integral_pow_mul_le_of_le_of_pow_mul_le (μ:=μ) (k:=k) hl hu
  simpa only [orderField,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    using And.intro hh hb

end P23081.V3

