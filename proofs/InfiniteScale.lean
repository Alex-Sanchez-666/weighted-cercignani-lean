import RiskRate
open MeasureTheory Real Set Filter Topology
open scoped ContDiff
namespace P23081

theorem infiniteScale {ι : Type*} {l : Filter ι} {ε δ : ι → ℝ}
    (he : Tendsto ε l (𝓝[>] 0)) (hd : Tendsto δ l (𝓝[>] 0))
    (hr : Tendsto (fun i => ε i / δ i) l atTop)
    {h : R3 → ℝ} (hs : ContDiff ℝ ∞ h) (hc : HasCompactSupport h)
    (hm : (∫ x, M x*h x) = 0) (hI : 0 < energy 0 h) :
    Tendsto (fun i => bayes (initialLaw (δ i) maxwellLaw)
      (initialLaw (δ i) (preparation (perturb h (ε i))))) l (𝓝 0) := by
  have hz : Tendsto δ l (𝓝 0) := hd.mono_right nhdsWithin_le_nhds
  have hi : Tendsto (fun i => δ i / ε i) l (𝓝 0) := by
    have hv : Tendsto (fun i => (ε i / δ i)⁻¹) l (𝓝 0) := hr.inv_tendsto_atTop
    simpa only [inv_div] using hv
  have ht : Tendsto (fun i => ((δ i)^2 + excludedCoeff*δ i)/2 +
      18*(δ i/ε i)^2 / energy 0 h) l (𝓝 0) := by
    simpa using (((hz.pow 2).add (hz.const_mul excludedCoeff)).div_const 2).add
      (((hi.pow 2).const_mul 18).div_const (energy 0 h))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · exact Eventually.of_forall fun _ => bayesLower _ _
  have hp := perturbClass (by norm_num : (0:ℝ)<1/2) (by norm_num) (by norm_num : (1:ℝ)<2) hs hc
  filter_upwards [he.eventually self_mem_nhdsWithin,hd.eventually self_mem_nhdsWithin,
    (he.mono_right nhdsWithin_le_nhds).eventually hp] with i h₁ h₂ h₃
  exact bayesRate hs hc hm hI h₁ h₂ h₃
end P23081
