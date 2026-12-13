import Classification
open MeasureTheory Set Real Filter Topology
open scoped ContDiff
namespace P23081

theorem noLinearTerm {K : Kernel} {q m L : ℝ} {A : Set (R3 → ℝ)}
    (hm : 0 < m) (hm' : m < 1) (hl : 1 < L) (hc : ControlsRaw K m L q A)
    {h : R3 → ℝ} (hs : ContDiff ℝ ∞ h) (ht : HasCompactSupport h)
    (hp : Homogeneous (range mode) h) (ha : Homogeneous A h)
    (hw : (∫ x, M x*h x*speed x^q) = 1) : False := by
  obtain ⟨c,hc,hbound⟩ := hc
  obtain ⟨C,hC,he⟩ := generalExpansion K hs ht
  have hlim : Tendsto (fun e : ℝ => (quadraticForm K h+C)*e) (𝓝 0) (𝓝 0) := by
    simpa using (continuousAt_id (x := (0:ℝ))).tendsto.const_mul (quadraticForm K h+C)
  have hu : ∀ᶠ e in 𝓝 (0:ℝ), e < 1 ∧ (quadraticForm K h+C)*e < c ∧
      RatioClass m L (perturb h e) ∧
      |D K (fun x => M x * perturb h e x)-e^2*quadraticForm K h| ≤ C*|e|^3 :=
    (eventually_lt_nhds (by norm_num : (0:ℝ)<1)).and
      ((hlim.eventually (gt_mem_nhds hc)).and ((perturbClass hm hm' hl hs ht).and he))
  obtain ⟨e,⟨h₁,h₂,h₃,h₄⟩,he'⟩ := ((hu.filter_mono nhdsWithin_le_nhds).and
    (show ∀ᶠ e in 𝓝[>] (0:ℝ), 0 < e from self_mem_nhdsWithin)).exists
  have hb := hbound _ h₃ (by intro a; rw [scaledMoment,hp _ ⟨a,rfl⟩,mul_zero])
    (by intro a h; rw [scaledMoment,ha a h,mul_zero])
  rw [splitRaw h₃,scaledMoment h (fun x => speed x^q),hw,mul_one] at hb
  have hn : 0 ≤ E q (perturb h e) := by
    apply integral_nonneg
    intro x
    exact mul_nonneg (mul_pos (Mpos x) (rpow_pos_of_pos (speed_pos x) q)).le
      (phiBounds hm hm' hl (h₃.bounds x)).1
  rw [abs_of_pos he'] at h₄
  linarith [mul_nonneg hc.le hn,(abs_le.mp h₄).2,
    mul_lt_mul_of_pos_right h₂ he',mul_le_mul_of_nonneg_right h₁.le (mul_nonneg hC (sq_nonneg e))]

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V]
variable {A : ℝ → V}

theorem rawCriterion {K : Kernel} {q m L : ℝ}
    (hm : 0 < m) (hm' : m < 1) (hl : 1 < L)
    (hA : AnalyticOnNhd ℝ A (Ioi 0))
    (mass : represented A (fun _ => 1)) (kin : represented A (fun r => r^2)) :
    ControlsRaw K m L q (profiles A) ↔ represented A (powerW q) ∧ Controls K m L q (profiles A) := by
  constructor
  · intro h
    have hr : represented A (powerW q) := by
      by_contra hn
      obtain ⟨g,hg,hs,ha,hw⟩ := analyticWitness hA hn
      have hu (w : ℝ → ℝ) (h : represented A w) : (∫ r, g r*w r ∂μR) = 0 := by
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
      apply noLinearTerm hm hm' hl h ht hc hp
      · rintro f ⟨m,he⟩
        exact (radialMoment hs f (fun r => m (A r)) he).trans (ha m)
      · exact (radialMoment hs (fun x => speed x^q) (powerW q) (fun _ _ => rfl)).trans hw
    obtain ⟨c,hc,hbound⟩ := h
    refine ⟨hr,c,hc,?_⟩
    intro p hp hphys ha
    rw [← represented_eq hr hp ha]
    exact hbound p hp hphys ha
  rintro ⟨hr,c,hc,hbound⟩
  refine ⟨c,hc,?_⟩
  intro p hp hphys ha
  rw [represented_eq hr hp ha]
  exact hbound p hp hphys ha
end P23081
