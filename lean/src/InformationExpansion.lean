import CloudLikelihood
open MeasureTheory Real Filter Set
open scoped ContDiff
namespace P23081

theorem smallRatio {h : R3 → ℝ} (hs : ContDiff ℝ ∞ h) (hc : HasCompactSupport h)
    {B e : ℝ} (hb : 0 < B) (hh : ∀ x, |h x| ≤ B) (he : 0 < e) (ht : e*B ≤ 1/2) :
    RatioClass (1-e*B) (1+e*B) (perturb h e) := by
  have hu := mul_pos he hb
  refine ⟨by linarith,by linarith,by linarith,?_,contDiff_const.add (contDiff_const.mul hs),?_⟩
  · intro x
    have hx := abs_le.mp (hh x)
    unfold perturb
    constructor <;> nlinarith [hx.1,hx.2]
  apply HasCompactSupport.intro hc
  intro x hx
  have hz : h x = 0 := not_ne_iff.mp (fun hn => hx (subset_tsupport _ hn))
  simp [perturb,hz]

theorem kineticCubic {h : R3 → ℝ} (hs : ContDiff ℝ ∞ h) (hc : HasCompactSupport h)
    {B e : ℝ} (hb : 0 < B) (hh : ∀ x, |h x| ≤ B) (he : 0 < e) (ht : e*B ≤ 1/2) :
    |E 0 (perturb h e) - e^2 * energy 0 h / 2| ≤ e^3 * B * energy 0 h := by
  have hp := smallRatio hs hc hb hh he ht
  obtain ⟨hl,hu⟩ := perturbEnergy hs.continuous hc hp 0
  have hn : 0 ≤ energy 0 h := by
    apply integral_nonneg
    intro x
    have := Mpos x
    simp only [rpow_zero,mul_one]
    positivity
  have hz : 0 ≤ E 0 (perturb h e) := by
    apply nonneg_of_mul_nonneg_right (le_trans (by positivity) hl) (by positivity)
  have hw : E 0 (perturb h e) ≤ e^2 * energy 0 h := by nlinarith
  have hv := mul_le_mul_of_nonneg_left hw (mul_pos he hb).le
  rw [abs_le]
  constructor <;> linarith

theorem cloudCubic {C : Centers} [∀ n, IsFiniteMeasure (C n)] {h : R3 → ℝ}
    (hs : ContDiff ℝ ∞ h) (hc : HasCompactSupport h) (hm : (∫ x, M x * h x) = 0)
    {B e : ℝ} (hb : 0 < B) (hh : ∀ x, |h x| ≤ B) (he : 0 < e) (ht : e*B ≤ 1/2)
    (hi : Integrable count (ensemble C (preparation (perturb h e)))) :
    let Q := ensemble C (preparation (perturb h e))
    let N := ∫ z, count z ∂Q
    |(∫ z, cloudZ (perturb h e) z ∂Q) - N * (e^2 * energy 0 h / 2)| ≤
      N * (e^3 * B * energy 0 h) := by
  have hp := smallRatio hs hc hb hh he ht
  have hm' : (∫ x, M x * (perturb h e x-1)) = 0 := by
    simp_rw [show ∀ x, M x * (perturb h e x-1) = e * (M x * h x) by intro x; unfold perturb; ring]
    rw [integral_const_mul,hm,mul_zero]
  have hn : 0 ≤ ∫ z, count z ∂ensemble C (preparation (perturb h e)) :=
    integral_nonneg fun z => Nat.cast_nonneg _
  dsimp only
  rw [cloudKL hp hm' hi,← mul_sub,abs_mul,abs_of_nonneg hn]
  exact mul_le_mul_of_nonneg_left (kineticCubic hs hc hb hh he ht) hn
end P23081
