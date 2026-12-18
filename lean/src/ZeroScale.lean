import ClipGap
open MeasureTheory Real Set Filter Topology
open scoped ContDiff
namespace P23081

theorem weakRisk {h : R3 → ℝ} (hs : ContDiff ℝ ∞ h) (hc : HasCompactSupport h)
    (hm : (∫ x, M x*h x) = 0) {e d : ℝ}
    (hd : 0 < d) (hp : RatioClass (1/2) 2 (perturb h e)) :
    (1 - 2 * bayes (initialLaw d maxwellLaw) (initialLaw d (preparation (perturb h e))))^2 ≤
      2 * (e/d)^2 * energy 0 h := by
  have hm' : (∫ x, M x * (perturb h e x-1)) = 0 := by
    simp_rw [show ∀ x, M x * (perturb h e x-1) = e * (M x * h x) by intro x; unfold perturb; ring]
    rw [integral_const_mul,hm,mul_zero]
  have ha : 0 ≤ (d^2)⁻¹ := by positivity
  letI := preparationProb hp hm'
  letI := hardFinite ha d
  let C := hardCenters (d^2)⁻¹ d
  let Q := ensemble C (preparation (perturb h e))
  letI := cloudProb maxwellLaw (hardNormalized ha d)
  letI := cloudProb (preparation (perturb h e)) (hardNormalized ha d)
  have hi := countFinite ha d (preparation (perturb h e))
  have hj : Integrable (cloudZ (perturb h e)) Q :=
    (initialKL ha hp hm' hi).1.congr (actualLikelihood (hardNormalized ha d) hp hm')
  have hg := integratedGap (cloudZMeas hp.smooth.continuous.measurable) (cloudLikelihood hp hm' C) hj
  rw [cloudKL hp hm' hi] at hg
  rw [initialLaw,initialLaw,cloudBayes hp hm' (hardNormalized ha d),mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  apply hg.trans
  have ht : E 0 (perturb h e) ≤ e^2*energy 0 h := by
    linarith [(perturbEnergy hs.continuous hc hp 0).2]
  have hn : 0 ≤ ∫ z, count z ∂Q := integral_nonneg fun _ => Nat.cast_nonneg _
  have hu : (∫ z, count z ∂Q) ≤ (d^2)⁻¹ :=
    (initialMean _ hd).trans_le (meanBounds ha hd.le).2
  have hv : 0 ≤ energy 0 h := by
    apply integral_nonneg
    intro x
    simp only [rpow_zero,mul_one]
    exact mul_nonneg (Mpos _).le (sq_nonneg _)
  have hk := (mul_le_mul_of_nonneg_left ht hn).trans (mul_le_mul_of_nonneg_right hu
    (mul_nonneg (sq_nonneg _) hv))
  exact (mul_le_mul_of_nonneg_left hk (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by field_simp)

theorem zeroScale {ι : Type*} {l : Filter ι} {ε δ : ι → ℝ}
    (he : Tendsto ε l (𝓝 0)) (hd : Tendsto δ l (𝓝[>] 0))
    (hr : Tendsto (fun i => ε i / δ i) l (𝓝 0))
    {h : R3 → ℝ} (hs : ContDiff ℝ ∞ h) (hc : HasCompactSupport h)
    (hm : (∫ x, M x*h x) = 0) :
    Tendsto (fun i => bayes (initialLaw (δ i) maxwellLaw)
      (initialLaw (δ i) (preparation (perturb h (ε i))))) l (𝓝 (1/2)) := by
  let b := fun i => bayes (initialLaw (δ i) maxwellLaw)
    (initialLaw (δ i) (preparation (perturb h (ε i))))
  have ht : Tendsto (fun i => 2*(ε i/δ i)^2 * energy 0 h) l (𝓝 0) := by
    simpa using ((hr.pow 2).const_mul 2).mul_const (energy 0 h)
  have hp := perturbClass (by norm_num : (0:ℝ)<1/2) (by norm_num) (by norm_num : (1:ℝ)<2) hs hc
  apply Metric.tendsto_nhds.mpr
  intro r hR
  filter_upwards [ht.eventually (gt_mem_nhds (by positivity : (0:ℝ) < 4*r^2)),
    hd.eventually self_mem_nhdsWithin,he.eventually hp] with i hi hi' hj
  have hu : (1-2*b i)^2 < 4*r^2 := (weakRisk hs hc hm hi' hj).trans_lt hi
  change dist (b i) (1/2) < r
  rw [Real.dist_eq,abs_lt]
  constructor <;> nlinarith
end P23081
