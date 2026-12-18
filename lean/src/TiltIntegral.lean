import TiltTaylor
open MeasureTheory Real Set Filter Topology Asymptotics
open scoped ContDiff
namespace P23081
noncomputable def halfLine (t : ℝ) : ℂ := 1/2 + t*Complex.I
noncomputable def exponent (t I : ℝ) := (1/4+t^2)*I/2
noncomputable def singleTilt (h : R3 → ℝ) (t e : ℝ) :=
  ∫ x, tilt (halfLine t) (e*h x) ∂maxwellLaw

theorem halfNorm (t y : ℝ) :
    ‖Complex.exp (halfLine t * y)‖ = exp (y/2) := by
  rw [Complex.norm_exp]
  congr 1
  simp [halfLine]
  ring

theorem tiltNorm (t : ℝ) {x : ℝ} (hx : 0 < 1+x) :
    ‖tilt (halfLine t) x‖ = √(1+x) := by
  rw [tilt,halfNorm,Real.exp_half,Real.exp_log hx]

theorem singleInt {h : R3 → ℝ} {e : ℝ} (hp : RatioClass (1/2) 2 (perturb h e)) (t : ℝ) :
    Integrable (fun x => tilt (halfLine t) (e*h x)) maxwellLaw := by
  apply (sqrtInt hp).mono'
  · change AEStronglyMeasurable (fun x => Complex.exp (halfLine t * Real.log (perturb h e x))) _
    have := hp.smooth.continuous.measurable
    apply Measurable.aestronglyMeasurable
    fun_prop
  filter_upwards with x
  exact (tiltNorm t (hp.lower.trans_le (hp.bounds x).1)).le

theorem singleBound {h : R3 → ℝ} {e : ℝ} (hp : RatioClass (1/2) 2 (perturb h e))
    (hs : ContDiff ℝ ∞ h) (hc : HasCompactSupport h) (hm : (∫ x, M x*h x) = 0)
    (t : ℝ) : ‖singleTilt h t e‖ ≤ 1 := by
  have hu : ‖singleTilt h t e‖ ≤ affinity (perturb h e) :=
    norm_integral_le_of_norm_le (sqrtInt hp) (Eventually.of_forall fun x =>
      (tiltNorm t (hp.lower.trans_le (hp.bounds x).1)).le)
  have hi : 0 ≤ energy 0 h := by
    apply integral_nonneg
    intro x
    simp only [Real.rpow_zero,mul_one]
    exact mul_nonneg (Mpos _).le (sq_nonneg _)
  linarith [affinityGap hs hc hm hp,show 0 ≤ e^2 * energy 0 h / 18 by positivity]

theorem halfCoeff (t I : ℝ) :
    (halfLine t * halfLine t - halfLine t)/2 * I = -(exponent t I : ℂ) := by
  unfold halfLine exponent
  push_cast
  ring_nf
  simp [Complex.I_sq]
  ring
end P23081
