import ImpactOperator
open MeasureTheory Real Set Filter
namespace P23081

noncomputable def impactDiss (g : R3 → ℝ) (p : (R3 × R3) × R3) :=
  max (inner ℝ (p.1.1-p.1.2) p.2) 0 *
  diss (g p.1.1*g p.1.2)
    (g (p.1.1-kick p.1.1 p.1.2 p.2)*g (p.1.2+kick p.1.1 p.1.2 p.2))
noncomputable def impactBase : Measure ((R3 × R3) × R3) := (volume.prod volume).prod surface
noncomputable def impactProduction (g : R3 → ℝ) := ∫ z, impactDiss g z ∂impactBase

theorem impactDissMeas {g : R3 → ℝ} (hm : Measurable g) : Measurable (impactDiss g) := by
  unfold impactDiss kick diss
  fun_prop

variable {h : R3 → ℝ} {T e A B t : ℝ} {f : GasField}

theorem CloudWindow.impactDissEq (hw : CloudWindow h T e A B f) (t : ℝ) (x : R3)
    (p : R3 × R3) :
    (Integrable (fun ω => impactDiss (f t x) (p,ω)) surface ↔
      Integrable (fun a => hardTerm f t x (p,a)) angles) ∧
    (∫ ω, impactDiss (f t x) (p,ω) ∂surface) = ∫ a, hardTerm f t x (p,a) ∂angles := by
  have hg : Measurable (f t x) := (hw.mild.sectionMeas t).comp
    (f := fun v => (x,v)) (measurable_const.prodMk measurable_id)
  let H := fun y => diss (f t x p.1*f t x p.2) (postProduct (f t x) p.1 p.2 y)
  have hm : Measurable H := by
    have hh := postMeas hg p.1 p.2
    unfold H diss
    fun_prop
  have he (y) : H (-y) = H y := by unfold H; rw [postEven]
  have hh : (fun ω => impactDiss (f t x) (p,ω)) = impactTest (p.1-p.2) H := by
    funext ω
    unfold impactDiss impactTest H
    rw [postImpact]
  rw [hh]
  exact ⟨impactIntegrable _ hm he,impactIntegral _ hm he⟩

theorem impactNonneg {g : R3 → ℝ} (hp : ∀ v, 0 < g v) (z : (R3 × R3) × R3) :
    0 ≤ impactDiss g z := by
  apply mul_nonneg (le_max_right _ _)
  have h (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 0 ≤ diss a b := by
    rw [diss,log_div hb.ne' ha.ne']
    apply div_nonneg _ (by norm_num)
    rcases le_total a b with h|h
    · exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (log_le_log ha h))
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h) (sub_nonpos.mpr (log_le_log hb h))
  exact h _ _ (mul_pos (hp _) (hp _)) (mul_pos (hp _) (hp _))

theorem CloudWindow.impactProductionEq (hw : CloudWindow h T e A B f)
    (ht : t ∈ Icc 0 T) (x : R3) :
    Integrable (impactDiss (f t x)) impactBase ∧ impactProduction (f t x) = D hardSection (f t x) := by
  have hg : Measurable (f t x) := (hw.mild.sectionMeas t).comp
    (f := fun v => (x,v)) (measurable_const.prodMk measurable_id)
  have hp : ∀ v, 0 < f t x v := hw.mild.strictPos hw.time hw.small ht x
  have hi := (hw.hardIntegral ht x).1
  unfold base at hi
  have hj : Integrable (impactDiss (f t x)) impactBase := by
    apply (integrable_prod_iff (impactDissMeas hg).aestronglyMeasurable).mpr
    refine ⟨hi.prod_right_ae.mono (fun p hh => (hw.impactDissEq t x p).1.mpr hh),?_⟩
    simp_rw [Real.norm_eq_abs,abs_of_nonneg (impactNonneg hp _),(hw.impactDissEq t x _).2]
    exact hi.integral_prod_left
  refine ⟨hj,?_⟩
  unfold impactProduction impactBase at *
  rw [integral_prod _ hj,hardFormula,base,integral_prod _ hi]
  simp_rw [(hw.impactDissEq t x _).2]
end P23081
