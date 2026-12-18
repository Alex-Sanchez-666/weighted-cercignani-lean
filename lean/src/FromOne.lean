import ProfileAlgebra
import BareThresholds
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}
variable {P W b : ℝ → ℝ} {γ L : ℝ}

lemma Profile.plus_one (h : Profile P) : Profile (fun r => P (1+r)) := by
  obtain ⟨C,hC,hc⟩ := h.comp
  refine ⟨h.meas.comp (measurable_const.add measurable_id),
    fun x hx => h.pos _ (by linarith),C,hC,?_⟩
  intro x y hx hy hxy hyx
  exact hc (1+x) (1+y) (by linarith) (by linarith) (by linarith) (by linarith)

theorem Radial.from_one (hw : Radial W) (hp : Profile P) : Below W P ↔
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 1 ≤ r → W r ≤ C*P r := by
  have eq : ∀ r : ℝ, 1 ≤ r → ramp 2 P r / r^2 = P r := by
    intro r hr
    have h : 0 < r := by linarith
    rw [ramp,Real.rpow_two,mul_comm]
    exact mul_div_cancel_right₀ _ (by positivity)
  constructor
  · rintro ⟨K,hK,hk⟩
    have hu : Below W (quotientCost (ramp 2 P)) := by
      refine ⟨K,hK,?_⟩
      filter_upwards [hk,eventually_ge_atTop (1:ℝ)] with x hx ht
      rw [quotientCost,eq x ht]
      exact hx
    obtain ⟨C,hC,hc⟩ := (single_scale hw (hp.ramp _)).mp hu
    exact ⟨C,hC,fun r hr => by rw [← eq r hr]; exact hc r hr⟩
  rintro ⟨C,hC,hc⟩
  exact ⟨C,hC,(eventually_ge_atTop (1:ℝ)).mono hc⟩

theorem Angular.capped_from_one (h : Angular 3 b) (hg : -(3:ℝ) < γ) (hw : Radial W)
    (hl : 1 < L) :
    Controls {f : Density 3 | Capped L f} (product γ b) W ↔
      ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 1 ≤ r → W r ≤ C*A (beta 3 b) γ r :=
  (h.capped_criterion hg hw hl).trans (hw.from_one (h.profiles γ).1.plus_one)

theorem Angular.moments_from_one (h : Angular 3 b) (hg : -(3:ℝ) < γ) (hw : Radial W)
    (hl : 1 < L) {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {F : ℝ → V} (ha : MomentProfiles F) :
    Controls (momentRatios 0 L F) (product γ b) W ↔
      ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 1 ≤ r → W r ≤ C*A (beta 3 b) γ r :=
  (h.capped_moments hg hw hl ha).trans (hw.from_one (h.profiles γ).1.plus_one)

end P23081.V3

