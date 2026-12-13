import Concentration
open MeasureTheory Real Set Filter
open scoped ContDiff
namespace P23081

noncomputable def affinity (p : R3 → ℝ) := ∫ x, √(p x) ∂maxwellLaw

theorem sqrtGap {t : ℝ} (ht : 0 < t) (hu : t ≤ 2) :
    √t + (t-1)^2/18 ≤ (t+1)/2 := by
  have he := Real.sq_sqrt ht.le
  have hl := Real.sqrt_nonneg t
  have hb : (√t+1)^2 ≤ 9 := by nlinarith
  have hi := mul_le_mul_of_nonneg_left hb (sq_nonneg (√t-1))
  rw [← mul_pow,show (√t-1)*(√t+1) = t-1 by nlinarith] at hi
  nlinarith

theorem sqrtInt {m L : ℝ} {p : R3 → ℝ} (hp : RatioClass m L p) :
    Integrable (fun x => √(p x)) maxwellLaw := by
  apply Integrable.of_bound hp.smooth.continuous.measurable.sqrt.aestronglyMeasurable (√L)
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _)]
  exact Real.sqrt_le_sqrt (hp.bounds x).2

theorem affinityGap {h : R3 → ℝ} {e : ℝ} (hs : ContDiff ℝ ∞ h) (hc : HasCompactSupport h)
    (hm : (∫ x, M x*h x) = 0) (hp : RatioClass (1/2) 2 (perturb h e)) :
    affinity (perturb h e) + e^2 * energy 0 h / 18 ≤ 1 := by
  let p := perturb h e
  have hj : Integrable h maxwellLaw := hs.continuous.integrable_of_hasCompactSupport hc
  have hk : Integrable (fun x => h x ^ 2) maxwellLaw :=
    (hs.continuous.pow 2).integrable_of_hasCompactSupport (by
      apply HasCompactSupport.intro hc
      intro x hx
      have hz : h x = 0 := not_ne_iff.mp (fun hn => hx (subset_tsupport _ hn))
      simp [hz])
  have hi := hk.const_mul (e^2/18)
  have hb : (∫ x, √(p x) + (e^2/18)*h x^2 ∂maxwellLaw) ≤
      ∫ x, (1:ℝ) + (e/2)*h x ∂maxwellLaw := by
    apply integral_mono ((sqrtInt hp).add hi) ((integrable_const _).add (hj.const_mul _))
    intro x
    have ht := sqrtGap (hp.lower.trans_le (hp.bounds x).1) (hp.bounds x).2
    change √(p x) + e^2/18*h x^2 ≤ 1+e/2*h x
    unfold p perturb at *
    linarith
  have hv : energy 0 h = ∫ x, h x^2 ∂maxwellLaw := by
    rw [maxwellExpectation]; simp [energy]
  have hz : (∫ x, h x ∂maxwellLaw) = 0 := by rw [maxwellExpectation,hm]
  rw [integral_add (sqrtInt hp) hi,integral_add (integrable_const _) (hj.const_mul _),
    integral_const_mul,integral_const_mul,hz,← hv,integral_const,measureReal_univ_eq_one,
    one_smul,mul_zero,add_zero] at hb
  unfold affinity
  linarith
end P23081
