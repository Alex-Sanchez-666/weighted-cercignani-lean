import MainTheorem
open MeasureTheory Real Set Filter Topology
namespace P23081

theorem signedRatio {k a b : ℝ} {w : ℝ → Six} {g : ℝ → ℝ}
    (h : Family k a b w g) (K : Kernel) {q c s : ℝ}
    (hw : FirstOrder g q c) (hs : |s| = 1) (hc : 1 ≤ c*s) :
    (∀ᶠ e in 𝓝[>] (0:ℝ), e ≤ entropy3 g q (s*e)) ∧
    Tendsto (fun e => D K (density g (s*e)) / entropy3 g q (s*e)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  obtain ⟨_,_,_,_,_,_,hd⟩ := h
  obtain ⟨hq,C,hC,he⟩ := hd K
  obtain ⟨_,_,hw'⟩ := hw
  have ht : Tendsto (fun e : ℝ => s*e) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((continuousAt_id (x := (0:ℝ))).tendsto.const_mul s).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  have hl : ∀ᶠ e in 𝓝[>] (0:ℝ), e ≤ entropy3 g q (s*e) := by
    filter_upwards [ht.eventually hw',self_mem_nhdsWithin] with e hw₁ hp
    apply le_trans _ hw₁.1
    change e ≤ c*(s*e)
    have hp' : 0 < e := hp
    nlinarith
  refine ⟨hl,ratio (fun e => D K (density g (s*e))) (fun e => entropy3 g q (s*e))
    (Q (boltzmann K).scatter g+C) ?_ hl⟩
  have hb : ∀ᶠ e in 𝓝[>] (0:ℝ), C*e < Q (boltzmann K).scatter g := by
    have hu : Tendsto (fun e : ℝ => C*e) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((continuousAt_id (x := (0:ℝ))).tendsto.const_mul C).mono_left
        (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
    exact hu.eventually (gt_mem_nhds hq)
  filter_upwards [ht.eventually he,hb,self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0:ℝ)<1))] with e he' hb' hp hu
  have hp' : 0 < e := hp
  have hs' : s^2 = 1 := by rw [← sq_abs,hs,one_pow]
  change |D K (density g (s*e)) - (s*e)^2 * Q (boltzmann K).scatter g| ≤ C * |s*e|^3 at he'
  rw [mul_pow,hs',one_mul,abs_mul,hs,one_mul,abs_of_pos hp'] at he'
  obtain ⟨he₁,he₂⟩ := abs_le.mp he'
  have hu' : e < 1 := hu
  constructor
  · linarith [mul_le_mul_of_nonneg_right hb'.le (sq_nonneg e)]
  · linarith [mul_le_mul_of_nonneg_right hu'.le (mul_nonneg hC (sq_nonneg e))]

theorem exceptionalOne :
    ∃ g, Family 1 (-1) 1 (v 1) g ∧ ∀ K : Kernel,
      Tendsto (fun e => D K (density g (-e)) / entropy3 g (-1) (-e)) (𝓝[>] (0:ℝ)) (𝓝 0) ∧
      Tendsto (fun e => D K (density g e) / entropy3 g 1 e) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  obtain ⟨g,h⟩ := allWeights 1
  norm_num [c₃,c₄] at h
  refine ⟨g,h,fun K => ?_⟩
  have ha := (signedRatio h K h.2.2.2.2.1 (s := -1) (by norm_num) (by norm_num)).2
  have hb := (signedRatio h K h.2.2.2.2.2.1 (s := 1) (by norm_num) (by norm_num)).2
  constructor
  · norm_num at ha; exact ha
  · simpa using hb
end P23081
