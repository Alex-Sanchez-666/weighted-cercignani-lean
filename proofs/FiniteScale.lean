import NormalTilt
open MeasureTheory Real Set Filter Topology ProbabilityTheory
open scoped ContDiff
namespace P23081
variable {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {ε δ : ι → ℝ} {τ : ℝ}

theorem finiteScale (he : Tendsto ε l (𝓝[>] 0)) (hd : Tendsto δ l (𝓝[>] 0))
    (hr : Tendsto (fun i => ε i / δ i) l (𝓝 τ)) (ht : 0 ≤ τ)
    {h : R3 → ℝ} (hs : ContDiff ℝ ∞ h) (hc : HasCompactSupport h)
    (hm : (∫ x, M x*h x) = 0) (hI : 0 < energy 0 h) :
    Tendsto (fun i => bayes (initialLaw (δ i) maxwellLaw)
      (initialLaw (δ i) (preparation (perturb h (ε i))))) l
      (𝓝 (normalCDF (-(τ*√(energy 0 h))/2))) := by
  let Z := fun i => cloudZ (perturb h (ε i))
  let P := fun i => initialLaw (δ i) maxwellLaw
  let s := τ*√(energy 0 h)
  let F := fun (i : ι) (t : ℝ) => kernelFT t * tiltMean (P i) (Z i) (frequency t)
  let G := fun t => kernelFT t * tiltMean (gaussianReal 0 1) (gaussianShift s) (frequency t)
  have hp := (he.mono_right nhdsWithin_le_nhds).eventually
    (perturbClass (by norm_num : (0:ℝ)<1/2) (by norm_num) (by norm_num : (1:ℝ)<2) hs hc)
  have hmz (i : ι) : Measurable (Z i) := by
    apply cloudZMeas
    have := hs.continuous.measurable
    unfold perturb
    fun_prop
  have hlim : Tendsto (fun i => ∫ t, F i t) l (𝓝 (∫ t, G t)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun t => ‖kernelFT t‖) _ _
      kernelInt.norm
    · filter_upwards with t
      have h₁ := tiltedLimit he hd hr hs hc hm hI (frequency t)
      rw [matchNormal hI.le] at h₁
      exact h₁.const_mul (kernelFT t)
    · filter_upwards [hp] with i hi
      exact (riskFourier (hmz i) (initialRoot hm hi (δ i)).1).1.aestronglyMeasurable
    · filter_upwards [hp] with i hi
      filter_upwards with t
      unfold F
      rw [norm_mul]
      have h₁ := initialRoot hm hi (δ i)
      exact mul_le_of_le_one_right (norm_nonneg _) (tiltDom h₁.1 h₁.2 _)
  have hg : Measurable (gaussianShift s) := by unfold gaussianShift; fun_prop
  have hgf := (riskFourier hg (normalRoot s)).2
  change _ = ∫ t, G t at hgf
  rw [← hgf] at hlim
  have hreal := (Complex.continuous_re.tendsto _).comp hlim
  rw [Complex.ofReal_re] at hreal
  have hfinal := hreal.div_const 2
  rw [show (∫ u, clipExp (gaussianShift s u) ∂gaussianReal 0 1)/2 =
    normalCDF (-s/2) from gaussianTest (by unfold s; positivity)] at hfinal
  apply hfinal.congr'
  filter_upwards [hp] with i hi
  have hm' : (∫ x, M x * (perturb h (ε i) x-1)) = 0 := by
    simp_rw [show ∀ x, M x * (perturb h (ε i) x-1) = ε i * (M x * h x) by intro x; unfold perturb; ring]
    rw [integral_const_mul,hm,mul_zero]
  have hfi := (riskFourier (hmz i) (initialRoot hm hi (δ i)).1).2
  change _ = ∫ t, F i t at hfi
  change (∫ t, F i t).re/2 = _
  rw [← hfi,Complex.ofReal_re,initialLaw,initialLaw,cloudBayes hi hm'
    (hardNormalized (by positivity) (δ i))]
end P23081
