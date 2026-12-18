import InactiveSphere
open MeasureTheory Real Set Filter Topology
namespace P23081
variable {h : R3 → ℝ} {T e A B d t r c C : ℝ} {f : GasField}

open scoped ContDiff NNReal

theorem paperEstimate {b : ℝ → ℝ} (hb : FiniteAngular b) {γ : ℝ} (hg : -3 < γ)
    (hs : ContDiff ℝ ∞ h) (hc : HasCompactSupport h)
    {L : ℝ≥0} (hl : ∀ x, ‖fderiv ℝ h x‖₊ ≤ L) :
    (∀ e : ℝ, (∀ x, |e*h x| ≤ 1/2) →
      allD γ b (fun x => M x * perturb h e x) ∈
      Icc 0 (9/4*e^2*(L:ℝ)^2*angularMoment b*relativeMoment γ)) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ e in 𝓝 (0:ℝ),
      |allD γ b (fun x => M x * perturb h e x) - e^2*allQ γ b h| ≤ C * |e|^3) ∧
    (0 < angularMoment b → h ≠ 0 → 0 < allQ γ b h) := by
  have hn : 0 ≤ᵐ[volume.restrict (Ioc (0:ℝ) (π/2))] (fun t => t^2 * folded b t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht' : t ≤ π := by linarith [ht.1,ht.2]
    exact mul_nonneg (sq_nonneg _) (mul_nonneg (add_nonneg (hb.pos _ ⟨ht.1,ht'⟩)
      (hb.pos _ ⟨by linarith [ht.1,ht.2],by linarith [ht.1]⟩))
        (sin_nonneg_of_nonneg_of_le_pi ht.1.le ht'))
  have hp : 0 < 2*π := by positivity
  by_cases ha : 0 < angularMoment b
  · let K : Kernel := ⟨γ,hg,b,hb.meas,hb.pos,hb.angular,pos_of_mul_pos_right ha hp.le⟩
    have hf := lipschitzWith_of_nnnorm_fderiv_le (hs.differentiable (by simp)) hl
    refine ⟨fun _ he => explicitEstimate K hf he,?_,fun _ hx => strictSphereQ K hs hc hx⟩
    obtain ⟨D',hd,hu⟩ := generalExpansion K hs hc
    refine ⟨D',hd,?_⟩
    filter_upwards [hu] with e he
    change |sphereD K (fun x => M x * perturb h e x) - e^2*sphereQ K h| ≤ _
    have hm : Measurable M := by unfold M gaussian; fun_prop
    have hm2 : Measurable (perturb h e) := measurable_const.add (measurable_const.mul hs.continuous.measurable)
    rw [sphereDEq K (hm.mul hm2),
      sphereQEq K hs.continuous.measurable]
    exact he
  have hz : angularMoment b = 0 :=
    le_antisymm (le_of_not_gt ha) (mul_nonneg hp.le (integral_nonneg_of_ae hn))
  refine ⟨fun e _ => ?_,⟨0,le_rfl,Eventually.of_forall fun e => ?_⟩,fun h' => (ha h').elim⟩
  · simp [hz,(hb.inactive ha γ _).1]
  simp [(hb.inactive ha γ _).1,(hb.inactive ha γ h).2]
end P23081
