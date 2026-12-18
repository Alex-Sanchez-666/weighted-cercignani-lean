import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas

open MeasureTheory
set_option linter.unusedSectionVars false
namespace P23081
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [CompleteSpace V]
variable (μ : Measure ℝ) [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]
  (u : ℝ → V) (hu : Continuous u) (hc : HasCompactSupport u)

include hu hc in
theorem gramInt (l : V →L[ℝ] ℝ) : Integrable (fun x => l (u x) • u x) μ :=
  ((l.continuous.comp hu).smul hu).integrable_of_hasCompactSupport hc.smul_left

include hu hc in
noncomputable def gram : (V →L[ℝ] ℝ) →ₗ[ℝ] V where
  toFun l := ∫ x, l (u x) • u x ∂μ
  map_add' l m := by
    simp only [ContinuousLinearMap.add_apply,add_smul]
    exact integral_add (gramInt μ u hu hc l) (gramInt μ u hu hc m)
  map_smul' c l := by
    simp only [ContinuousLinearMap.smul_apply,smul_assoc,RingHom.id_apply]
    exact integral_smul c _

include hu hc in
theorem momentRange (y : V) :
    (∃ l : V →L[ℝ] ℝ, (∫ x, l (u x) • u x ∂μ) = y) ↔
    ∀ m : V →L[ℝ] ℝ, (∀ x, m (u x) = 0) → m y = 0 := by
  constructor
  · rintro ⟨l,rfl⟩ m hm
    rw [← m.integral_comp_comm (gramInt μ u hu hc l)]
    simp [hm]
  intro h
  change y ∈ LinearMap.range (gram μ u hu hc)
  by_contra hy
  obtain ⟨f,hf,hz⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hy (by infer_instance)
  let m := LinearMap.toContinuousLinearMap f
  apply hf
  apply h m
  intro x
  by_contra hx
  have he : f (gram μ u hu hc m) = 0 := by
    have hh : f (gram μ u hu hc m) ∈ (⊥ : Submodule ℝ ℝ) := by
      rw [← hz]
      exact ⟨_,⟨m,rfl⟩,rfl⟩
    exact hh
  change m (∫ t, m (u t) • u t ∂μ) = 0 at he
  have hi := gramInt μ u hu hc m
  rw [← m.integral_comp_comm hi] at he
  have hm := m.continuous.comp hu
  have hp : 0 < ∫ t, m (m (u t) • u t) ∂μ := by
    apply integral_pos_of_integrable_nonneg_nonzero (x := x)
      (m.continuous.comp (hm.smul hu)) (m.integrable_comp hi)
    · intro t
      simp only [Pi.zero_apply,Function.comp_apply,map_smul,smul_eq_mul]
      exact mul_self_nonneg _
    · simp [hx]
  exact hp.ne' he
end P23081
