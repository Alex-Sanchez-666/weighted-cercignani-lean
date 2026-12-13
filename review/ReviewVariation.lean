import ReviewRadial
open MeasureTheory Real Set Filter Topology InformationTheory
open scoped ContDiff
namespace P23081
variable {a b : ℝ} {w : ℝ → ℝ}

theorem paperVariation (ha : 0 < a) (hab : a < b)
    (hw : ∀ r ∈ Icc a b, ContDiffAt ℝ ∞ w r) (hp : ∀ r ∈ Ioo a b, 0 < w r) :
    (∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → tsupport g ⊆ Icc a b →
      Integrable (fun r => g r • tests w r) μR →
      (∀ i ∈ ({0,1,2} : Set (Fin 6)),
        (∫ x : R3, (M x*g ‖x‖) • tests w ‖x‖) i = 0) →
      HasDerivAt (weighted3 w g) 0 0) ↔ RationalOn w a b := by
  rw [← criterion μR hab hw hp]
  constructor
  · intro h g hg he
    have hu := h g hg.1 ((closedShell hg.1.continuous).mpr hg.2.1) hg.2.2
    rw [shellIntegral ha hg.2.1,show weighted3 w g = functional μR w g from
      funext (weighted3_eq ha w g hg.2.1)] at hu
    exact hu he
  intro h g hg hs hi he
  have hu := (closedShell hg.continuous).mp hs
  rw [shellIntegral ha hu] at he
  rw [show weighted3 w g = functional μR w g from funext (weighted3_eq ha w g hu)]
  exact h g ⟨hg,hu,hi⟩ he

theorem paperPower (ha : 0 < a) (hab : a < b) {q : ℝ} (hq : q ≠ 0) :
    ¬ RationalOn (powerW q) a b := by
  rintro ⟨α,β,δ,h⟩
  refine powcor (show 0 < a+1 by linarith) (show a+1 < b+1 by linarith) q hq ⟨α,β,δ,?_⟩
  intro x hx
  simpa only [powerW,show 1+(x-1)=x by ring] using
    h (x-1) ⟨by linarith [hx.1],by linarith [hx.2]⟩

theorem paperFailure (ha : 0 < a) (hab : a < b)
    (hw : ∀ r ∈ Icc a b, ContDiffAt ℝ ∞ w r) (hp : ∀ r ∈ Ioo a b, 0 < w r)
    (hr : ¬ RationalOn w a b) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ (liftG (translate g)) ∧
      Function.support (liftG (translate g)) ⊆ {x | a < ‖x‖ ∧ ‖x‖ < b} ∧
      (∀ e : ℝ, (∫ u : R3, (density (translate g) e u-M u) • tests w ‖u‖) =
        e • vec 0 0 0 0 1 0 ∧ (∫ u : R3, (density (translate g) e u-M u) • u) = 0) ∧
      (∀ᶠ e in 𝓝[>] (0:ℝ), e ≤ weighted3 w g e) ∧
      ∀ K : Kernel, Tendsto (fun e => sphereD K (density (translate g) e) / weighted3 w g e)
        (𝓝[>] (0:ℝ)) (𝓝 0) := by
  obtain ⟨g,hg,hs,hm,he,ht⟩ := singleFailure ha hab hw hp hr
  refine ⟨g,hg,hs,hm,he,fun K => ?_⟩
  have hd (e : ℝ) : Measurable (density (translate g) e) := by
    have hM : Continuous M := by unfold M gaussian; fun_prop
    exact (hM.mul (continuous_const.add (continuous_const.mul hg.continuous))).measurable
  simp_rw [sphereDEq K (hd _)]
  exact ht K
end P23081
