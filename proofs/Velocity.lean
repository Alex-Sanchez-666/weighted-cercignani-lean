import Maxwell
import Mathlib.Analysis.InnerProductSpace.Calculus
open MeasureTheory Set Filter Topology
open scoped ContDiff
namespace P23081
abbrev R3 := EuclideanSpace ℝ (Fin 3)
noncomputable def speed (x : R3) := 1 + ‖x‖
noncomputable def liftG (g : ℝ → ℝ) (x : R3) := g (speed x)

theorem liftSmooth (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g)
    (hs : Function.support g ⊆ Ioo (2:ℝ) 3) :
    ContDiff ℝ ∞ (liftG g) ∧ Function.support (liftG g) ⊆ {x | 1 < ‖x‖ ∧ ‖x‖ < 2} := by
  have hu : Function.support (liftG g) ⊆ {x | 1 < ‖x‖ ∧ ‖x‖ < 2} := by
    intro x hx
    have he : 1 + ‖x‖ ∈ Ioo (2:ℝ) 3 := hs hx
    exact ⟨by linarith [he.1],by linarith [he.2]⟩
  refine ⟨contDiff_iff_contDiffAt.mpr ?_, hu⟩
  intro x
  by_cases hx : x = 0
  · subst x
    have hz : liftG g =ᶠ[𝓝 (0:R3)] (fun _ => 0) := by
      filter_upwards [Metric.ball_mem_nhds (0:R3) (by norm_num : (0:ℝ)<1)] with t ht
      rw [Metric.mem_ball,dist_zero_right] at ht
      by_contra h
      exact (hu h).1.not_gt ht
    exact contDiffAt_const.congr_of_eventuallyEq hz
  exact hg.contDiffAt.comp x (contDiffAt_const.add (contDiffAt_id.norm ℝ hx))

variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
structure Elastic (ν : Measure Ω) where
  v₁ : Ω → R3
  v₂ : Ω → R3
  jump : Ω → R3
  m₁ : Measurable v₁
  m₂ : Measurable v₂
  mj : Measurable jump
  energy : ∀ z, ‖v₁ z+jump z‖^2 + ‖v₂ z-jump z‖^2 = ‖v₁ z‖^2 + ‖v₂ z‖^2
  finite : Integrable (fun z => ‖jump z‖^2) ν

noncomputable def Elastic.scatter (S : Elastic ν) : Scatter ν where
  a := speed ∘ S.v₁
  b := speed ∘ S.v₂
  c := fun z => speed (S.v₁ z + S.jump z)
  d := fun z => speed (S.v₂ z - S.jump z)
  ma := measurable_const.add S.m₁.norm
  mb := measurable_const.add S.m₂.norm
  mc := measurable_const.add (S.m₁.add S.mj).norm
  md := measurable_const.add (S.m₂.sub S.mj).norm
  r := fun z => 2*‖S.jump z‖
  ac := by
    intro z
    simp only [Function.comp_apply,speed,add_sub_add_left_eq_sub]
    simpa using abs_norm_sub_norm_le (S.v₁ z + S.jump z) (S.v₁ z)
  bd := by
    intro z
    simp only [Function.comp_apply,speed,add_sub_add_left_eq_sub]
    simpa using abs_norm_sub_norm_le (S.v₂ z - S.jump z) (S.v₂ z)
  finite := by simpa only [mul_pow] using S.finite.const_mul ((2:ℝ)^2)

theorem velocityCounterexample (ν : Measure Ω) (k : ℝ) (h0 : k ≠ 0) (h1 : k ≠ 1) (h2 : k ≠ 2) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ (liftG g) ∧
      Function.support (liftG g) ⊆ {x | 1 < ‖x‖ ∧ ‖x‖ < 2} ∧
      (∫ x, g x • v k x ∂μM) = vec 0 0 1 0 (c₄ k) 0 ∧
      (∀ᶠ ε in 𝓝[>] (0:ℝ), (∀ x, bounded (1+ε*liftG g x)) ∧ ε ≤ W μM g (k-2) ε ∧ ε ≤ W μM g k ε) ∧
      ∀ S : Elastic ν, ∀ q ∈ ({k-2,k} : Set ℝ),
        Tendsto (fun ε => P S.scatter g ε / W μM g q ε) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  obtain ⟨g,hg,hs,hm,hw,hl⟩ := maxwellCounterexample ν k h0 h1 h2
  obtain ⟨ht,hu⟩ := liftSmooth g hg hs
  exact ⟨g,ht,hu,hm,hw.mono (fun _ h => ⟨fun x => h.1 (speed x),h.2⟩),fun S => hl S.scatter⟩
end P23081
