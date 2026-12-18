import SmoothResponse
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

open scoped ContDiff
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {F : ℝ → V} {q : ℝ}

theorem raw_witness (hA : AnalyticOnNhd ℝ F (Ioi 0))
    (mass : represented F (fun _ => 1)) (kin : represented F (fun r => r^2))
    (hn : ¬ represented F (powerW q)) :
    ∃ h : R3 → ℝ, ContDiff ℝ ∞ h ∧ HasCompactSupport h ∧
      Homogeneous (range mode) h ∧ Homogeneous (profiles F) h ∧
      (∫ x, M x*h x*speed x^q) = 1 ∧ ∀ x y, ‖x‖ = ‖y‖ → h x = h y := by
  haveI : CompleteSpace V := FiniteDimensional.complete ℝ V
  obtain ⟨g,hg,hs,ha,hw⟩ := analyticWitness hA hn
  have hu (w : ℝ → ℝ) (h : represented F w) : (∫ r, g r*w r ∂μR) = 0 := by
    obtain ⟨m,hf⟩ := h
    rw [← ha m]
    apply integral_congr_ae
    filter_upwards with r
    by_cases hz : g r = 0
    · simp [hz]
    rw [hf r (by linarith [(hs hz).1])]
  have hp := radialPhysical hs hg.continuous (hu _ mass) (hu _ kin)
  have ht : ContDiff ℝ ∞ (fun x : R3 => g ‖x‖) := by
    simpa only [show liftG (translate g) = fun u => g ‖u‖ from funext (translate_norm g)]
      using (onShell (by norm_num : (0:ℝ)<1) hg hs).1
  have hc : HasCompactSupport (fun x : R3 => g ‖x‖) := by
    apply HasCompactSupport.intro (isCompact_closedBall (0:R3) 2)
    intro x hx
    by_contra h
    exact hx (by rw [Metric.mem_closedBall,dist_zero_right]; exact (hs h).2.le)
  refine ⟨_,ht,hc,hp,?_,?_,fun x y h => congrArg g h⟩
  · rintro f ⟨m,he⟩
    exact (radialMoment hs f (fun r => m (F r)) he).trans (ha m)
  exact (radialMoment hs (fun x => speed x^q) (powerW q) (fun _ _ => rfl)).trans hw

end P23081.V3

