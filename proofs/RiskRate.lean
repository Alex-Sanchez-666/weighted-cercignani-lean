import AffinityProduct
open MeasureTheory Real Set Filter
open scoped ContDiff
namespace P23081

theorem geometricRisk {r b : ℝ} (hr : 0 ≤ r) (hb : 0 < b) (h : r+b ≤ 1) (n : ℕ) :
    (1 + n*b)*r^n ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,Nat.cast_add,Nat.cast_one]
    have ht : (1+((n:ℝ)+1)*b)*r ≤ 1+n*b := by
      have hn : 0 ≤ (n:ℝ)*b := by positivity
      nlinarith [mul_le_mul_of_nonneg_right (show r ≤ 1 by linarith) hn,
        mul_le_mul_of_nonneg_left (show r ≤ 1 by linarith) hb.le]
    exact le_trans (le_of_eq (by ring)) ((mul_le_mul_of_nonneg_right ht (pow_nonneg hr n)).trans ih)

theorem riskCount {r b : ℝ} (hr : 0 ≤ r) (hb : 0 < b) (h : r+b ≤ 1) (n : ℕ) (d : ℝ) :
    r^n ≤ (d^2*n - 1)^2 + 2*d^2/b := by
  have ht := geometricRisk hr hb h n
  have hu : r^n ≤ 1 := pow_le_one₀ hr (by linarith)
  have hk : (n:ℝ)*r^n ≤ 1/b := by
    rw [le_div_iff₀ hb]
    linarith [pow_nonneg hr n]
  have h₁ := mul_le_mul_of_nonneg_left hk (sq_nonneg d)
  have h₂ := mul_le_mul_of_nonneg_left hu (sq_nonneg (d^2*n - 1))
  have h₃ := mul_nonneg (sq_nonneg (d^2*n)) (pow_nonneg hr n)
  rw [show 2*d^2/b = 2*(d^2*(1/b)) by ring]
  linarith

theorem bayesRate {h : R3 → ℝ} (hs : ContDiff ℝ ∞ h) (hc : HasCompactSupport h)
    (hm : (∫ x, M x*h x) = 0) (hI : 0 < energy 0 h) {e d : ℝ}
    (he : 0 < e) (hd : 0 < d) (hp : RatioClass (1/2) 2 (perturb h e)) :
    bayes (initialLaw d maxwellLaw) (initialLaw d (preparation (perturb h e))) ≤
      (d^2 + excludedCoeff*d)/2 + 18*(d/e)^2 / energy 0 h := by
  let p := perturb h e
  let b := e^2 * energy 0 h / 18
  have hb : 0 < b := by unfold b; positivity
  have hm' : (∫ x, M x * (perturb h e x-1)) = 0 := by
    simp_rw [show ∀ x, M x * (perturb h e x-1) = e * (M x * h x) by intro x; unfold perturb; ring]
    rw [integral_const_mul,hm,mul_zero]
  have ha : 0 ≤ (d^2)⁻¹ := by positivity
  letI := hardFinite ha d
  have hz := cloudZMeas hp.smooth.continuous.measurable
  let P := initialLaw d maxwellLaw
  have ht := initialMSE maxwellLaw hd
  let G := fun z => (d^2 * count z - 1)^2 + 2*d^2/b
  have hg : Measurable G := by have := countMeas; unfold G; fun_prop
  have hf : Measurable (fun z => clipExp (cloudZ p z)) := by
    unfold clipExp p; fun_prop
  have hu : (∫ z, clipExp (cloudZ p z) ∂P) ≤ ∫ z, G z ∂P := by
    apply ensembleBound (C := hardCenters (d^2)⁻¹ d) hf hg (clipInt (P := P) hz)
      (ht.1.add (integrable_const _))
    intro n x
    simp only [G,count,integral_const,measureReal_univ_eq_one,one_smul]
    exact (productRisk hp n).trans (riskCount (integral_nonneg fun _ => sqrt_nonneg _)
      hb (affinityGap hs hc hm hp) n d)
  unfold G at hu
  rw [integral_add ht.1 (integrable_const _),integral_const,measureReal_univ_eq_one,one_smul] at hu
  rw [initialLaw,initialLaw,cloudBayes hp hm' (hardNormalized ha d)]
  have heq : 2*d^2/b = 2*(18*(d/e)^2 / energy 0 h) := by unfold b; field_simp
  rw [heq] at hu
  unfold P initialLaw p at hu
  unfold initialLaw at ht
  linarith [ht.2]
end P23081
