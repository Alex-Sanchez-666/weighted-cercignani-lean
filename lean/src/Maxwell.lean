import Radial
open MeasureTheory Real Filter Set Topology
open scoped ContDiff NNReal
namespace P23081

noncomputable def ρ (x : ℝ) := √(2/π) * (x-1)^2 * exp (-((x-1)^2/2))
noncomputable def μM : Measure ℝ := volume.withDensity fun x => ENNReal.ofReal (ρ x)

instance : μM.IsOpenPosMeasure := by
  have hm : Continuous ρ := by unfold ρ; fun_prop
  apply Measure.AbsolutelyContinuous.isOpenPosMeasure (μ := (volume : Measure ℝ))
  apply withDensity_absolutelyContinuous' hm.measurable.ennreal_ofReal.aemeasurable
  filter_upwards [show ∀ᵐ x : ℝ, x ≠ 1 from by rw [ae_iff]; simp] with x hx
  apply ne_of_gt
  rw [ENNReal.ofReal_pos]
  unfold ρ
  have hn := sub_ne_zero.mpr hx
  positivity

instance : IsLocallyFiniteMeasure μM := by
  let K : ℝ≥0 := ⟨√(2/π)*2, by positivity⟩
  have hu : μM ≤ K • (volume : Measure ℝ) := by
    change μM ≤ (K : ENNReal) • (volume : Measure ℝ)
    rw [← withDensity_const]
    apply withDensity_mono
    filter_upwards with x
    rw [← ENNReal.ofReal_coe_nnreal]
    apply ENNReal.ofReal_le_ofReal
    change ρ x ≤ √(2/π)*2
    unfold ρ
    rw [mul_assoc,exp_neg,← div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply (div_le_iff₀ (exp_pos _)).mpr
    linarith [add_one_le_exp ((x-1)^2/2)]
  exact Measure.isLocallyFiniteMeasure_of_le hu

theorem maxwellCounterexample {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω)
    (k : ℝ) (h0 : k ≠ 0) (h1 : k ≠ 1) (h2 : k ≠ 2) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ Function.support g ⊆ Ioo (2:ℝ) 3 ∧
      (∫ x, g x • v k x ∂μM) = vec 0 0 1 0 (c₄ k) 0 ∧
      (∀ᶠ ε in 𝓝[>] (0:ℝ), (∀ x, bounded (1+ε*g x)) ∧ ε ≤ W μM g (k-2) ε ∧ ε ≤ W μM g k ε) ∧
      ∀ S : Scatter ν, ∀ q ∈ ({k-2,k} : Set ℝ),
        Tendsto (fun ε => P S g ε / W μM g q ε) (𝓝[>] (0:ℝ)) (𝓝 0) :=
  radialCounterexample μM k h0 h1 h2
end P23081
