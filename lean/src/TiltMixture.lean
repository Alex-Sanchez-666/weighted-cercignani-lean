import TiltCloud
open MeasureTheory Real Set Filter Topology
open scoped ContDiff
namespace P23081

theorem initialRoot {h : R3 → ℝ} {e : ℝ} (hm : (∫ x, M x*h x) = 0)
    (hp : RatioClass (1/2) 2 (perturb h e)) (d : ℝ) :
    Integrable (fun z => exp (cloudZ (perturb h e) z/2)) (initialLaw d maxwellLaw) ∧
      (∫ z, exp (cloudZ (perturb h e) z/2) ∂initialLaw d maxwellLaw) ≤ 1 := by
  have hm' : (∫ x, M x * (perturb h e x-1)) = 0 := by
    simp_rw [show ∀ x, M x * (perturb h e x-1) = e * (M x * h x) by intro x; unfold perturb; ring]
    rw [integral_const_mul,hm,mul_zero]
  letI := preparationProb hp hm'
  exact likelihoodRoot (Q := initialLaw d (preparation (perturb h e)))
    (cloudZMeas hp.smooth.continuous.measurable) (cloudLikelihood hp hm' _)

theorem powerInt {w : ℂ} (hw : ‖w‖ ≤ 1) (d : ℝ) :
    Integrable (fun z : Cloud => w^z.1) (initialLaw d maxwellLaw) := by
  have hm : Measurable (fun z : Cloud => w^z.1) :=
    cloudMeas fun n => by change Measurable (fun _ : Sector n => w^n); fun_prop
  apply Integrable.of_bound hm.aestronglyMeasurable 1
  filter_upwards with z
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) hw

theorem tiltMixture {h : R3 → ℝ} (hs : ContDiff ℝ ∞ h) (hc : HasCompactSupport h)
    (hm : (∫ x, M x*h x) = 0) {e : ℝ} (hp : RatioClass (1/2) 2 (perturb h e)) (t d : ℝ) :
    tiltMean (initialLaw d maxwellLaw) (cloudZ (perturb h e)) t =
    ∫ z : Cloud, (singleTilt h t e)^z.1 ∂initialLaw d maxwellLaw := by
  letI := hardFinite (by positivity : 0 ≤ (d^2)⁻¹) d
  have hz := cloudZMeas hp.smooth.continuous.measurable
  have hf : Measurable (fun z => Complex.exp (halfLine t * cloudZ (perturb h e) z)) := by fun_prop
  have hg : Measurable (fun z : Cloud => (singleTilt h t e)^z.1) :=
    cloudMeas fun n => by change Measurable (fun _ : Sector n => (singleTilt h t e)^n); fun_prop
  have hi := tiltMeanInt hz (initialRoot hm hp d).1 t
  have hj := powerInt (singleBound hp hs hc hm t) d
  unfold tiltMean initialLaw at *
  rw [ensembleIntegral hf hi,ensembleIntegral hg hj]
  apply tsum_congr
  intro n
  apply integral_congr_ae
  filter_upwards with x
  change tiltMean (sample maxwellLaw n) (logRatio (perturb h e)) t =
    ∫ _ : Fin n → R3, (singleTilt h t e)^n ∂sample maxwellLaw n
  rw [sampleTilt,integral_const,measureReal_univ_eq_one,one_smul]
end P23081
