import SphereForms
import Signs
open MeasureTheory Real Set Filter Topology Metric
open scoped ContDiff
namespace P23081
variable {k a b : ℝ} {w : ℝ → Six} {g : ℝ → ℝ}

theorem Family.compactLift (h : Family k a b w g) : HasCompactSupport (liftG g) := by
  apply HasCompactSupport.intro (isCompact_closedBall (0:R3) 2)
  intro x hx
  by_contra hn
  exact hx (by simpa [mem_closedBall] using (h.2.1 hn).2.le)

theorem Family.densityMeas (h : Family k a b w g) (e : ℝ) : Measurable (density g e) := by
  have hm : Measurable M := by unfold M gaussian; fun_prop
  exact hm.mul (measurable_const.add (measurable_const.mul h.1.continuous.measurable))

theorem Family.densityTail (h : Family k a b w g) (e : ℝ) (x : R3) (hx : 2 ≤ ‖x‖) :
    density g e x = M x := by
  have hz : liftG g x = 0 := by
    by_contra hn
    exact hx.not_gt (h.2.1 hn).2
  simp [density,hz]

theorem Family.sphereExpansion (h : Family k a b w g) (K : Kernel) :
    Integrable (sphereKernel K (formPair K (liftG g))) sphereBase ∧
    0 < sphereQ K (liftG g) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ e in 𝓝 (0:ℝ),
      Integrable (sphereKernel K (entropyPair K (density g e))) sphereBase ∧
      |sphereD K (density g e) - e^2*sphereQ K (liftG g)| ≤ C*|e|^3 := by
  obtain ⟨B,hB⟩ := ContDiff.lipschitzWith_of_hasCompactSupport h.compactLift h.1 (by simp)
  obtain ⟨hq,C,hC,hD⟩ := h.2.2.2.2.2.2 K
  rw [sphereQEq K h.1.continuous.measurable]
  refine ⟨sphereQInt K hB,hq,C,hC,?_⟩
  have hp := perturbClass (m := 1/2) (L := 2) (by norm_num) (by norm_num) (by norm_num) h.1 h.compactLift
  filter_upwards [hp,hD] with e he hd
  rw [sphereDEq K (h.densityMeas e)]
  exact ⟨sphereDInt K he,hd⟩

theorem Family.sphereRatio (h : Family k a b w g) (K : Kernel) {q c s : ℝ}
    (hw : FirstOrder g q c) (hs : |s| = 1) (hc : 1 ≤ c*s) :
    (∀ᶠ e in 𝓝[>] (0:ℝ), e ≤ entropy3 g q (s*e)) ∧
    Tendsto (fun e => sphereD K (density g (s*e)) / entropy3 g q (s*e)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  simp_rw [sphereDEq K (h.densityMeas _)]
  exact signedRatio h K hw hs hc

theorem sphereGeneralExpansion (K : Kernel) {u : R3 → ℝ} (hs : ContDiff ℝ ∞ u)
    (hc : HasCompactSupport u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ e in 𝓝 (0:ℝ),
      |sphereD K (fun x => M x * perturb u e x) - e^2*sphereQ K u| ≤ C * |e|^3 := by
  have hm : Measurable M := by unfold M gaussian; fun_prop
  have hp (e : ℝ) : Measurable (fun x => M x * perturb u e x) :=
    hm.mul (measurable_const.add (measurable_const.mul hs.continuous.measurable))
  simp_rw [sphereDEq K (hp _),sphereQEq K hs.continuous.measurable]
  exact generalExpansion K hs hc
end P23081
