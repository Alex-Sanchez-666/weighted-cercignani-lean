import ForcedMoments
import Classification
import Equivalence
import Necessary
open MeasureTheory Real Set Filter Topology
open scoped ContDiff
namespace P23081
variable {h : R3 → ℝ} {e : ℝ}

theorem entropyRaw (g : ℝ → ℝ) (q e : ℝ) :
    entropy3 g q e = raw q (perturb (liftG g) e) := by
  apply integral_congr_ae
  filter_upwards with x
  rw [density,mul_div_cancel_left₀ _ (Mpos x).ne',perturb]
  ring

theorem oneCancellation {m L : ℝ} {p : R3 → ℝ} (hp : RatioClass m L p)
    (hf : FixedMoments (fun x => M x*p x))
    (hw : FixedWeightedEnergy (-1) (fun x => M x*p x)) :
    raw 1 p + raw (-1) p = E 1 p + E (-1) p := by
  rw [splitRaw hp,splitRaw hp]
  have he := forcedOne hp hf hw
  unfold variationMoment at he
  linarith

theorem forcedEntropyBound (hs : ContDiff ℝ ∞ h) (hc : HasCompactSupport h) :
    ∀ᶠ e in 𝓝 (0:ℝ), FixedMoments (fun x => M x*perturb h e x) →
      FixedWeightedEnergy (-1) (fun x => M x*perturb h e x) →
      |raw 1 (perturb h e) + raw (-1) (perturb h e)| ≤
        (energy 1 h+energy (-1) h)*e^2 := by
  filter_upwards [perturbClass (m := 1/2) (L := 2) (by norm_num) (by norm_num) (by norm_num)
    hs hc] with e hp
  intro hf hw
  rw [oneCancellation hp hf hw]
  have hb (q : ℝ) : 0 ≤ E q (perturb h e) ∧ E q (perturb h e) ≤ energy q h * e^2 := by
    obtain ⟨hl,hu⟩ := perturbEnergy hs.continuous hc hp q
    constructor
    · nlinarith [mul_nonneg (sq_nonneg e) (energyNonneg q h)]
    · nlinarith
  rw [abs_of_nonneg (add_nonneg (hb 1).1 (hb (-1)).1),add_mul]
  exact add_le_add (hb 1).2 (hb (-1)).2

theorem exceptionalCancellation {g : ℝ → ℝ} (hs : ContDiff ℝ ∞ (liftG g))
    (hc : HasCompactSupport (liftG g)) :
    ∀ᶠ e in 𝓝 (0:ℝ), FixedMoments (density g e) → FixedWeightedEnergy (-1) (density g e) →
      |entropy3 g 1 e + entropy3 g (-1) e| ≤
      (energy 1 (liftG g)+energy (-1) (liftG g))*e^2 := by
  simp_rw [entropyRaw]
  exact forcedEntropyBound hs hc
end P23081
