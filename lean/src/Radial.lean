import Collision
import Mathlib.Analysis.Calculus.ContDiff.RCLike
open MeasureTheory Set Filter Topology
open scoped ContDiff
namespace P23081
variable {Ω : Type} [MeasurableSpace Ω]

structure Scatter (ν : Measure Ω) where
  a : Ω → ℝ
  b : Ω → ℝ
  c : Ω → ℝ
  d : Ω → ℝ
  ma : Measurable a
  mb : Measurable b
  mc : Measurable c
  md : Measurable d
  r : Ω → ℝ
  ac : ∀ z, |c z-a z| ≤ r z/2
  bd : ∀ z, |d z-b z| ≤ r z/2
  finite : Integrable (fun z => r z^2) ν

variable {ν : Measure Ω}
noncomputable def P (S : Scatter ν) (g : ℝ → ℝ) (ε : ℝ) :=
  let p := fun x => 1+ε*g x
  production ν (p ∘ S.a) (p ∘ S.b) (p ∘ S.c) (p ∘ S.d)

theorem quadratic (S : Scatter ν) (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g)
    (hs : Function.support g ⊆ Ioo (2:ℝ) 3) :
    ∃ C : ℝ, ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 ≤ P S g ε ∧ P S g ε ≤ C*ε^2 := by
  have hc : HasCompactSupport g := by
    apply HasCompactSupport.intro (isCompact_Icc (a := (2:ℝ)) (b := 3))
    intro x hx
    by_contra h
    exact hx (Ioo_subset_Icc_self (hs h))
  obtain ⟨L,hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hg (by simp)
  let r := fun z => (L : ℝ)*S.r z
  have hi : Integrable (fun z => r z^2) ν := by
    simpa only [r,mul_pow] using S.finite.const_mul ((L:ℝ)^2)
  refine ⟨9/4*(∫ z, r z^2 ∂ν),?_⟩
  filter_upwards [small g hg.continuous hs,self_mem_nhdsWithin] with ε he hp
  have hp' : 0 < ε := hp
  let p := fun x => 1+ε*g x
  have hm : Measurable p := (continuous_const.add (continuous_const.mul hg.continuous)).measurable
  have hd (x y : ℝ) (z : Ω) (h : |x-y| ≤ S.r z/2) : |p x-p y| ≤ ε*r z/2 := by
    have hu := hL.dist_le_mul x y
    rw [Real.dist_eq,Real.dist_eq] at hu
    rw [show p x-p y = ε*(g x-g y) by unfold p; ring,abs_mul,abs_of_pos hp']
    have ht := hu.trans (mul_le_mul_of_nonneg_left h L.coe_nonneg)
    unfold r
    nlinarith [mul_le_mul_of_nonneg_left ht hp'.le]
  apply estimate ν (p ∘ S.a) (p ∘ S.b) (p ∘ S.c) (p ∘ S.d) r ε hi
  · have ma := hm.comp S.ma
    have mb := hm.comp S.mb
    have mc := hm.comp S.mc
    have md := hm.comp S.md
    exact ((((mc.mul md).sub (ma.mul mb)).mul
      (((mc.mul md).div (ma.mul mb)).log)).div_const 4).aestronglyMeasurable
  · intro z
    exact ⟨he _,he _,he _,he _,hd _ _ z (S.ac z),hd _ _ z (S.bd z)⟩

theorem radialCounterexample (μ : Measure ℝ) [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (k : ℝ) (h0 : k ≠ 0) (h1 : k ≠ 1) (h2 : k ≠ 2) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ Function.support g ⊆ Ioo (2:ℝ) 3 ∧
      (∫ x, g x • v k x ∂μ) = vec 0 0 1 0 (c₄ k) 0 ∧
      (∀ᶠ ε in 𝓝[>] (0:ℝ), (∀ x, bounded (1+ε*g x)) ∧ ε ≤ W μ g (k-2) ε ∧ ε ≤ W μ g k ε) ∧
      ∀ S : Scatter ν, ∀ q ∈ ({k-2,k} : Set ℝ),
        Tendsto (fun ε => P S g ε / W μ g q ε) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  obtain ⟨g,hg,hs,hm,hw,hl⟩ := simultaneous μ k h0 h1 h2
  refine ⟨g,hg,hs,hm,(small g hg.continuous hs).and hw,?_⟩
  intro S
  obtain ⟨C,hC⟩ := quadratic S g hg hs
  exact hl _ C hC
end P23081
