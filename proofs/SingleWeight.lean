import RadialMeasure
open MeasureTheory Set Filter Topology Real
open scoped ContDiff
namespace P23081

noncomputable def weighted3 (w g : ℝ → ℝ) (e : ℝ) :=
  ∫ u : R3, w ‖u‖ * density (translate g) e u * log (density (translate g) e u / M u)

theorem weighted3_eq {a b : ℝ} (ha : 0 < a) (w g : ℝ → ℝ)
    (hs : Function.support g ⊆ Ioo a b) (e : ℝ) :
    weighted3 w g e = functional μR w g e := by
  unfold functional weighted3
  rw [← radiusIntegral (fun r => w r * cost (e*g r)) (by
    intro x hx
    have hz : g x = 0 := by
      by_contra hn
      linarith [(hs hn).1]
    simp [hz,cost])]
  apply integral_congr_ae
  filter_upwards with u
  simp only [density,translate_norm,cost,smul_eq_mul,mul_div_cancel_left₀ _ (Mpos u).ne']
  ring

theorem singleFailure {a b : ℝ} (ha : 0 < a) (hab : a < b) {w : ℝ → ℝ}
    (hw : ∀ r ∈ Icc a b, ContDiffAt ℝ ∞ w r) (hp : ∀ r ∈ Ioo a b, 0 < w r)
    (hr : ¬ RationalOn w a b) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ (liftG (translate g)) ∧
      Function.support (liftG (translate g)) ⊆ {u | a < ‖u‖ ∧ ‖u‖ < b} ∧
      (∀ e : ℝ, (∫ u : R3, (density (translate g) e u-M u) • tests w ‖u‖) =
        e • vec 0 0 0 0 1 0 ∧ (∫ u : R3, (density (translate g) e u-M u) • u) = 0) ∧
      (∀ᶠ e in 𝓝[>] (0:ℝ), e ≤ weighted3 w g e) ∧
      ∀ K : Kernel, Tendsto (fun e => D K (density (translate g) e) / weighted3 w g e)
        (𝓝[>] (0:ℝ)) (𝓝 0) := by
  obtain ⟨g,hg,hm⟩ := rationalWitness μR hab hw hr
  obtain ⟨ht,hs⟩ := onShell ha hg.1 hg.2.1
  have hl : ∀ᶠ e in 𝓝[>] (0:ℝ), e ≤ weighted3 w g e := by
    filter_upwards [(variableWeight μR hg hw hp).filter_mono nhdsWithin_le_nhds] with e hu
    have he : (∫ r, g r*w r ∂μR) = 1 := by
      change (∫ r, g r*tests w r 4 ∂μR) = _
      rw [scalarMoment μR hg,hm]; rfl
    rw [weighted3_eq ha w g hg.2.1]
    simpa only [he,mul_one] using hu.1
  refine ⟨g,ht,hs,?_,hl,?_⟩
  · intro e
    refine ⟨?_,momentum _ _⟩
    rw [← hm,← radiusIntegral (fun r => g r • tests w r) (by
      intro x hx
      have hz : g x = 0 := by
        by_contra hn
        linarith [(hg.2.1 hn).1]
      simp [hz]),← integral_smul]
    apply integral_congr_ae
    filter_upwards with u
    simp only [density,translate_norm,← mul_smul]
    congr 1
    ring
  intro K
  have hc : HasCompactSupport (translate g) := by
    apply HasCompactSupport.intro (isCompact_Icc (a := a+1) (b := b+1))
    intro x hx
    by_contra hn
    have ht' : x-1 ∈ Ioo a b := hg.2.1 hn
    exact hx ⟨by linarith [ht'.1],by linarith [ht'.2]⟩
  have hd : ContDiff ℝ ∞ (translate g) := hg.1.comp (contDiff_id.sub contDiff_const)
  obtain ⟨L,hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hd (by simp)
  obtain ⟨H,hH⟩ := hc.exists_bound_of_continuous hd.continuous
  simp only [Real.norm_eq_abs] at hH
  have hh := (abs_nonneg _).trans (hH 0)
  let S := (boltzmann K).scatter
  let C := 5*H*(L:ℝ)^2*(∫ z, S.r z^2 ∂collisionMeasure K)
  have hi : 0 ≤ ∫ z, S.r z^2 ∂collisionMeasure K := integral_nonneg (fun _ => sq_nonneg _)
  have hC : 0 ≤ C := by unfold C; positivity
  have hlim : Tendsto (fun e : ℝ => |e| * H) (𝓝 0) (𝓝 0) := by
    simpa using (continuousAt_id (x := (0:ℝ))).abs.tendsto.mul_const H
  have hq : 0 < Q S (translate g) := by
    apply strictQ K hL (R := b) (ha.trans hab) (fun u hu => by
      by_contra hn
      exact (hs hn).2.not_gt hu)
    intro hz
    obtain ⟨e,he,hpos⟩ := (hl.and (show ∀ᶠ e in 𝓝[>] (0:ℝ), 0 < e from self_mem_nhdsWithin)).exists
    simp [weighted3,density,hz,div_self (Mpos _).ne'] at he
    exact hpos.not_ge he
  have hsmall : Tendsto (fun e : ℝ => C*e) (𝓝 0) (𝓝 0) := by
    simpa using (continuousAt_id (x := (0:ℝ))).tendsto.const_mul C
  apply ratio _ _ (Q S (translate g)+C) _ hl
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (hlim.eventually
    (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))),mem_nhdsWithin_of_mem_nhds
    (hsmall.eventually (gt_mem_nhds hq)),mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (by norm_num : (0:ℝ)<1))] with e he he₁ he₂ he₃
  have he' : 0 < e := he
  have hu : |P S (translate g) e-e^2*Q S (translate g)| ≤ C*e^3 := by
    have hb := remainder S hL hH (e := e) (le_of_lt he₁)
    rw [abs_of_pos he'] at hb
    exact hb.trans (le_of_eq (by unfold C; ring))
  obtain ⟨h₁,h₂⟩ := abs_le.mp hu
  rw [production_eq]
  change 0 ≤ P S (translate g) e ∧ P S (translate g) e ≤ _
  change C*e < Q S (translate g) at he₂
  change e < 1 at he₃
  constructor
  · linarith [mul_le_mul_of_nonneg_right he₂.le (sq_nonneg e)]
  · linarith [mul_le_mul_of_nonneg_right he₃.le (mul_nonneg hC (sq_nonneg e))]
end P23081
