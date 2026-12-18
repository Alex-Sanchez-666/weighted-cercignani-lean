import TiltMixture
open MeasureTheory Real Set Filter Topology
namespace P23081

theorem countL1 {d : ℝ} (hd : 0 < d) :
    Integrable (fun z => |d^2 * count z - 1|) (initialLaw d maxwellLaw) ∧
    (∫ z, |d^2 * count z - 1| ∂initialLaw d maxwellLaw) ≤ √(d^2+excludedCoeff*d) := by
  letI := cloudProb maxwellLaw (hardNormalized (by positivity : 0 ≤ (d^2)⁻¹) d)
  have hi : Integrable (fun z => d^2 * count z - 1) (initialLaw d maxwellLaw) :=
    ((countFinite (by positivity : 0 ≤ (d^2)⁻¹) d maxwellLaw).const_mul _).sub (integrable_const _)
  refine ⟨hi.abs,?_⟩
  have ht := initialMSE maxwellLaw hd
  have hj : Integrable (fun z => |d^2 * count z - 1|^2) (initialLaw d maxwellLaw) := by
    simp_rw [sq_abs]; exact ht.1
  have hu := meanSquareJensen hi.abs hj
  simp_rw [sq_abs] at hu
  exact Real.le_sqrt_of_sq_le (hu.trans ht.2)

theorem powerError {d e A : ℝ} (hd : 0 < d) (ha : 0 ≤ A) {w : ℂ} (hw : ‖w‖ ≤ 1) (n : ℕ) :
    ‖w^n - (↑(exp (-A*(e/d)^2)):ℂ)‖ ≤
      n * ‖w - (↑(exp (-A*e^2)):ℂ)‖ + (A*(e/d)^2)*|d^2*n-1| := by
  have ht : -A*e^2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
  have hy : ‖(↑(exp (-A*e^2)):ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
    exact exp_le_one_iff.mpr ht
  refine (norm_sub_le_norm_sub_add_norm_sub _ ((↑(exp (-A*e^2)):ℂ)^n) _).trans
    (add_le_add (unitPowerDiff hw hy n) ?_)
  rw [← Complex.ofReal_pow,← Real.exp_nat_mul,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  refine (expLipschitz (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) ht)
    (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _))).trans_eq ?_
  rw [show (n:ℝ)*(-A*e^2) - -A*(e/d)^2 = -(A*(e/d)^2*(d^2*n-1)) by field_simp; ring,
    abs_neg,abs_mul,abs_of_nonneg (by positivity : 0 ≤ A*(e/d)^2)]

theorem expectedPowerError {d e A : ℝ} (hd : 0 < d) (ha : 0 ≤ A) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖(∫ z : Cloud, w^z.1 ∂initialLaw d maxwellLaw) - (↑(exp (-A*(e/d)^2)):ℂ)‖ ≤
      (d^2)⁻¹ * ‖w - (↑(exp (-A*e^2)):ℂ)‖ + (A*(e/d)^2)*√(d^2+excludedCoeff*d) := by
  let P := initialLaw d maxwellLaw
  let c : ℂ := exp (-A*(e/d)^2)
  let b := ‖w - (↑(exp (-A*e^2)):ℂ)‖
  have hi : Integrable count P := countFinite (by positivity) d maxwellLaw
  have hj := (countL1 hd).1
  have he : c = ∫ _ : Cloud, c ∂P := by simp [P]
  change ‖(∫ z : Cloud, w^z.1 ∂P) - c‖ ≤ _
  rw [he,← integral_sub (powerInt hw d) (integrable_const _)]
  have hk : Integrable (fun z => count z*b + A*(e/d)^2*|d^2*count z-1|) P :=
    (hi.mul_const b).add (hj.const_mul _)
  refine (norm_integral_le_of_norm_le hk (Eventually.of_forall fun z => powerError hd ha hw z.1)).trans ?_
  rw [integral_add (hi.mul_const b) (hj.const_mul _),integral_mul_const,integral_const_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right ((initialMean maxwellLaw hd).trans_le
    (meanBounds (by positivity) hd.le).2) (norm_nonneg _))
    (mul_le_mul_of_nonneg_left (countL1 hd).2 (by positivity))
end P23081
