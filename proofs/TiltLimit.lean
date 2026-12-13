import TiltError
open MeasureTheory Real Set Filter Topology Asymptotics
open scoped ContDiff
namespace P23081
variable {ι : Type*} {l : Filter ι} {ε δ : ι → ℝ} {τ : ℝ}

theorem scaledRemainder (he : Tendsto ε l (𝓝[>] 0)) (hr : Tendsto (fun i => ε i / δ i) l (𝓝 τ))
    {r : ℝ → ℂ} (ho : r =o[𝓝 0] fun e => e^2) :
    Tendsto (fun i => ((δ i)^2)⁻¹ * ‖r (ε i)‖) l (𝓝 0) := by
  have ht := (ho.norm_left.tendsto_div_nhds_zero.comp (he.mono_right nhdsWithin_le_nhds)).mul (hr.pow 2)
  rw [zero_mul] at ht
  apply ht.congr'
  filter_upwards [he.eventually self_mem_nhdsWithin] with i hi
  have hp : 0 < ε i := hi
  dsimp
  rw [div_pow,div_eq_mul_inv,div_eq_mul_inv]
  field_simp

theorem tiltedLimit (he : Tendsto ε l (𝓝[>] 0)) (hd : Tendsto δ l (𝓝[>] 0))
    (hr : Tendsto (fun i => ε i / δ i) l (𝓝 τ))
    {h : R3 → ℝ} (hs : ContDiff ℝ ∞ h) (hc : HasCompactSupport h)
    (hm : (∫ x, M x*h x) = 0) (hI : 0 < energy 0 h) (t : ℝ) :
    Tendsto (fun i => tiltMean (initialLaw (δ i) maxwellLaw) (cloudZ (perturb h (ε i))) t)
      l (𝓝 (↑(exp (-exponent t (energy 0 h)*τ^2)):ℂ)) := by
  let A := exponent t (energy 0 h)
  have ha : 0 ≤ A := by unfold A exponent; positivity
  let c := fun i => (↑(exp (-A*(ε i/δ i)^2)):ℂ)
  have h₁ := scaledRemainder he hr (tiltApprox hs hc hm hI t)
  have hz := hd.mono_right nhdsWithin_le_nhds
  have h₂ : Tendsto (fun i => A*(ε i/δ i)^2 * √((δ i)^2+excludedCoeff*δ i)) l (𝓝 0) := by
    simpa using ((hr.pow 2).const_mul A).mul (((hz.pow 2).add (hz.const_mul excludedCoeff)).sqrt)
  have hu := h₁.add h₂
  rw [zero_add] at hu
  let f := fun i => tiltMean (initialLaw (δ i) maxwellLaw) (cloudZ (perturb h (ε i))) t
  have ht : Tendsto (fun i => f i - c i) l (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero]
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    · exact Eventually.of_forall fun _ => norm_nonneg _
    have hp := perturbClass (by norm_num : (0:ℝ)<1/2) (by norm_num) (by norm_num : (1:ℝ)<2) hs hc
    filter_upwards [hd.eventually self_mem_nhdsWithin,
      (he.mono_right nhdsWithin_le_nhds).eventually hp] with i hi hj
    unfold f
    rw [tiltMixture hs hc hm hj]
    exact expectedPowerError hi ha (singleBound hj hs hc hm t)
  have hv : Tendsto c l (𝓝 (↑(exp (-A*τ^2)):ℂ)) := ((Real.continuous_exp.tendsto _).comp ((hr.pow 2).const_mul (-A))).ofReal
  simpa only [sub_add_cancel,zero_add] using ht.add hv
end P23081
