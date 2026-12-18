import Variation
import MainTheorem
open MeasureTheory Set Real Filter Topology
open scoped ContDiff
namespace P23081

noncomputable def μR := μM.map (Homeomorph.subRight (1:ℝ))

instance : μR.IsOpenPosMeasure := by
  constructor
  intro U hu hn
  unfold μR
  rw [Measure.map_apply (Homeomorph.subRight (1:ℝ)).measurable hu.measurableSet]
  exact ((hu.preimage (Homeomorph.subRight (1:ℝ)).continuous).measure_pos μM
    (hn.preimage (Homeomorph.subRight (1:ℝ)).surjective)).ne'

instance : IsLocallyFiniteMeasure μR := by
  haveI : IsFiniteMeasureOnCompacts μR := by
    constructor
    intro U hu
    unfold μR
    rw [Measure.map_apply (Homeomorph.subRight (1:ℝ)).measurable hu.measurableSet]
    exact ((Homeomorph.subRight (1:ℝ)).isCompact_preimage.mpr hu).measure_lt_top
  infer_instance

theorem radiusIntegral {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (hf : ∀ r ≤ 0, f r = 0) :
    (∫ u : R3, M u • f ‖u‖) = ∫ r, f r ∂μR := by
  unfold μR
  rw [(Homeomorph.subRight (1:ℝ)).measurableEmbedding.integral_map]
  change _ = ∫ x, f (x-1) ∂μM
  rw [← polar (fun x => f (x-1)) (by intro x hx; apply hf; linarith)]
  simp [speed]

noncomputable def translate (g : ℝ → ℝ) (x : ℝ) := g (x-1)

theorem translate_norm (g : ℝ → ℝ) (u : R3) : liftG (translate g) u = g ‖u‖ := by
  simp [liftG,translate,speed]

theorem onShell {a b : ℝ} (ha : 0 < a) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hs : Function.support g ⊆ Ioo a b) :
    ContDiff ℝ ∞ (liftG (translate g)) ∧
    Function.support (liftG (translate g)) ⊆ {u | a < ‖u‖ ∧ ‖u‖ < b} := by
  have hu : Function.support (liftG (translate g)) ⊆ {u | a < ‖u‖ ∧ ‖u‖ < b} := by
    intro x hx
    exact hs (show g ‖x‖ ≠ 0 by rw [← translate_norm g x]; exact hx)
  refine ⟨contDiff_iff_contDiffAt.mpr ?_,hu⟩
  intro x
  by_cases hx : x = 0
  · subst x
    have hz : liftG (translate g) =ᶠ[𝓝 (0:R3)] (fun _ => 0) := by
      filter_upwards [Metric.ball_mem_nhds (0:R3) ha] with t ht
      rw [Metric.mem_ball,dist_zero_right] at ht
      by_contra h
      exact (hu h).1.not_gt ht
    exact contDiffAt_const.congr_of_eventuallyEq hz
  simp_rw [show liftG (translate g) = fun u => g ‖u‖ from funext (translate_norm g)]
  exact hg.contDiffAt.comp x (contDiffAt_id.norm ℝ hx)
end P23081
