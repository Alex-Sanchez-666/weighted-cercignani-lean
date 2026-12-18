import MainVariations
import Classification
import InformationExpansion
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}
open scoped ContDiff

variable {h : R3 → ℝ} {e B : ℝ}

lemma signed_ratio (hs : ContDiff ℝ ∞ h) (hc : HasCompactSupport h)
    (hb : 0 < B) (hh : ∀ x, |h x| ≤ B) (he : e ≠ 0) (ht : |e| * B ≤ 1/2) :
    RatioClass (1-|e| * B) (1+|e| * B) (P23081.perturb h e) := by
  have hu := mul_pos (abs_pos.mpr he) hb
  refine ⟨by linarith,by linarith,by linarith,?_,contDiff_const.add (contDiff_const.mul hs),?_⟩
  · intro x
    have hk : |e*h x| ≤ |e| * B := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hh x) (abs_nonneg _)
    unfold P23081.perturb
    exact ⟨by linarith [(abs_le.mp hk).1],by linarith [(abs_le.mp hk).2]⟩
  apply HasCompactSupport.intro hc
  intro x hx
  have hz : h x = 0 := not_ne_iff.mp (fun hn => hx (subset_tsupport _ hn))
  simp [P23081.perturb,hz]

lemma weighted_cubic (hs : ContDiff ℝ ∞ h) (hc : HasCompactSupport h)
    (hb : 0 < B) (hh : ∀ x, |h x| ≤ B) (he : e ≠ 0) (ht : |e| * B ≤ 1/2) (q : ℝ) :
    |E q (P23081.perturb h e) - e^2 * energy q h / 2| ≤ |e|^3 * B * energy q h := by
  have hp := signed_ratio hs hc hb hh he ht
  obtain ⟨hl,hu⟩ := perturbEnergy hs.continuous hc hp q
  have hn : 0 ≤ energy q h := by
    apply integral_nonneg
    intro x
    have hM := Mpos x
    have hsx := speed_pos x
    positivity
  have hz : 0 ≤ E q (P23081.perturb h e) := by
    apply nonneg_of_mul_nonneg_right (le_trans (by positivity) hl) (by positivity)
  have hw : E q (P23081.perturb h e) ≤ e^2 * energy q h := by
    nlinarith [mul_le_mul_of_nonneg_right ht hz]
  have hv := mul_le_mul_of_nonneg_left hw (mul_pos (abs_pos.mpr he) hb).le
  rw [pow_succ |e| 2,sq_abs,abs_le]
  constructor <;> linarith

end P23081.V3

