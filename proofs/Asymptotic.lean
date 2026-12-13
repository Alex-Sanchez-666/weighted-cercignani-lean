import Strict
open MeasureTheory Real Set Filter Topology
open scoped ContDiff NNReal
namespace P23081

theorem lift_nonzero {g : ℝ → ℝ} (hs : Function.support g ⊆ Ioo (2:ℝ) 3)
    {k a b : ℝ} (hm : (∫ x, g x • v k x ∂μM) = vec 0 0 a 0 b 0)
    (hn : a ≠ 0 ∨ b ≠ 0) : liftG g ≠ 0 := by
  intro h
  have hg : g = 0 := by
    ext x
    by_contra hx
    have hp : 2 < x := (hs hx).1
    obtain ⟨u,hu⟩ := exists_norm_eq R3 (show 0 ≤ x-1 by linarith)
    have he := congrFun h u
    simp only [liftG,speed,hu,add_sub_cancel,Pi.zero_apply] at he
    exact hx he
  rw [hg] at hm
  simp only [Pi.zero_apply,zero_smul,integral_zero] at hm
  rcases hn with ha|hb
  · exact ha (congrFun hm.symm 2)
  · exact hb (congrFun hm.symm 4)

theorem expansion (K : Kernel) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hs : Function.support g ⊆ Ioo (2:ℝ) 3) (hn : liftG g ≠ 0) :
    0 < Q (boltzmann K).scatter g ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ e in 𝓝 (0:ℝ),
      |D K (density g e) - e^2 * Q (boltzmann K).scatter g| ≤ C * |e|^3 := by
  have hc : HasCompactSupport g := by
    apply HasCompactSupport.intro (isCompact_Icc (a := (2:ℝ)) (b := 3))
    intro x hx
    by_contra h
    exact hx (Ioo_subset_Icc_self (hs h))
  obtain ⟨L,hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hg (by simp)
  obtain ⟨H,hH⟩ := hc.exists_bound_of_continuous hg.continuous
  simp only [Real.norm_eq_abs] at hH
  have hh := (abs_nonneg _).trans (hH 0)
  let S := (boltzmann K).scatter
  have hi : 0 ≤ ∫ z, S.r z^2 ∂collisionMeasure K := integral_nonneg (fun _ => sq_nonneg _)
  refine ⟨strictQ K hL (R := 2) (by norm_num) ?_ hn,
    5*H*(L:ℝ)^2*(∫ z, S.r z^2 ∂collisionMeasure K), by positivity, ?_⟩
  · intro x hx
    by_contra he
    exact ((liftSmooth g hg hs).2 he).2.not_gt hx
  · have ht : Tendsto (fun e : ℝ => |e| * H) (𝓝 0) (𝓝 0) := by
      simpa using (continuousAt_id (x := (0:ℝ))).abs.tendsto.mul_const H
    filter_upwards [ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))] with e he
    rw [production_eq]
    exact (remainder S hL hH (le_of_lt he)).trans (le_of_eq (by ring))

theorem mainExpansion (k : ℝ) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ (liftG g) ∧
      Function.support (liftG g) ⊆ {x | 1 < ‖x‖ ∧ ‖x‖ < 2} ∧
      (∀ e : ℝ, (∫ u : R3, (density g e u - M u) • v k (speed u)) =
        e • vec 0 0 (c₃ k) 0 (c₄ k) 0 ∧ (∫ u : R3, (density g e u - M u) • u) = 0) ∧
      ∀ K : Kernel, 0 < Q (boltzmann K).scatter g ∧
        ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ e in 𝓝 (0:ℝ),
          |D K (density g e) - e^2 * Q (boltzmann K).scatter g| ≤ C * |e|^3 := by
  obtain ⟨g,hg,hs,_,hm⟩ := witness μM k
  obtain ⟨ht,hu⟩ := liftSmooth g hg hs
  refine ⟨g,ht,hu,fun e => ⟨by rw [moment_polar k e g hs,hm],momentum g e⟩,?_⟩
  intro K
  apply expansion K hg hs
  apply lift_nonzero hs hm
  by_cases h : k = 2
  · right; subst k; norm_num [c₄]
  · left; unfold c₃; split
    · norm_num
    · simp
end P23081
