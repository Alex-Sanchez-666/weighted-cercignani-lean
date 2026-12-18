import BorderAngular
import PowerCostLaw
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {x y : ℝ}

lemma bracket_repr (q x : ℝ) : bracket q x = (√(1+x^2))^q := by
  rw [bracket,Real.sqrt_eq_rpow,← Real.rpow_mul (by positivity),show 1/2*q=q/2 by ring]

lemma bracket_ge (x : ℝ) : 1 ≤ √(1+x^2) := by
  simpa using Real.sqrt_le_sqrt (show 1 ≤ 1+x^2 by nlinarith)

lemma bracket_close (hx : 1 ≤ x) (_hy : 1 ≤ y) (h : x ≤ 2*y) :
    √(1+x^2) ≤ 2*√(1+y^2) := by
  have hi := pow_le_pow_left₀ (zero_le_one.trans hx) h 2
  apply (Real.sqrt_le_iff).mpr
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  exact ⟨by positivity,by linarith⟩

theorem bracket_radial (q : ℝ) : Radial (bracket q) := by
  have hm : Continuous (bracket q) := by
    unfold bracket
    apply Continuous.rpow_const (by fun_prop)
    exact fun x => Or.inl (by positivity)
  have hp (x : ℝ) : 0 < bracket q x := by unfold bracket; positivity
  refine ⟨⟨hm.measurable,fun x _ => hp x,2^|q|,
    Real.one_le_rpow (by norm_num) (abs_nonneg _),?_⟩,fun x _ => hp x,?_⟩
  · intro x y hx hy h₁ h₂
    rw [bracket_repr,bracket_repr]
    exact power_close _ (bracket_ge _) (bracket_ge _) (bracket_close hx hy h₁)
      (bracket_close hy hx h₂)
  intro R
  obtain ⟨C,hC⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=R)).bddAbove_image hm.continuousOn
  exact ⟨C,fun x hx hy => hC (mem_image_of_mem _ (show x ∈ Icc 0 R from ⟨hx,hy⟩))⟩

theorem bracket_power (q : ℝ) : Comparable (bracket q) (power q) := by
  have he : ∀ᶠ s : ℝ in atTop, √(1+s^2) ≤ 2*s ∧ s ≤ 2*√(1+s^2) := by
    filter_upwards [eventually_ge_atTop (1:ℝ)] with s hs
    refine ⟨Real.sqrt_le_iff.mpr ⟨by linarith,by nlinarith⟩,?_⟩
    nlinarith [bracket_ge s,Real.sq_sqrt (show 0 ≤ 1+s^2 by positivity)]
  constructor
  · refine ⟨2^|q|,by positivity,?_⟩
    filter_upwards [he,eventually_ge_atTop (1:ℝ)] with s hh hs
    rw [bracket_repr]; exact power_close q (bracket_ge _) hs hh.1 hh.2
  refine ⟨2^|q|,by positivity,?_⟩
  filter_upwards [he,eventually_ge_atTop (1:ℝ)] with s hh hs
  rw [bracket_repr]; exact power_close q hs (bracket_ge _) hh.2 hh.1

end P23081.V3

