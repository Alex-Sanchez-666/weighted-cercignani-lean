import PrintedPolar
import Relaxation
open MeasureTheory Real Set
open scoped ENNReal
namespace P23081.Alignment
open P23081.V3
variable {d : ℕ}

/- mixtures.tex, last paragraph. The entropy bound H may be zero.
   The admissible strictly positive cap used in Theorem 1.1 is H+1. -/
theorem decayFromSublevel {b : ℝ → ℝ} {ν j γ : ℝ} (hb : PrintedPolar d b ν j)
    (hg : -(d : ℝ) < γ) (hcrit : 2 ≤ γ + ν) {H : ℝ} (hH : 0 ≤ H) :
    ∃ c : ℝ, 0 < c ∧ ∀ {T t : ℝ} {f : ℝ → Density d} {h : ℝ → ℝ},
      EntropyTrajectory (V3.product γ b) f h 0 T → h 0 ≤ H → t ∈ Icc 0 T →
      Gas (H+1) (f t) ∧ h t ≤ h 0 * exp (-c*t) := by
  have hc : 0 < H + 1 := by linarith
  have hw := (hb.main hg hc 0).mpr ⟨hcrit, by linarith⟩
  rw [show V3.bracket 0 = V3.power 0 by funext r; simp [V3.bracket,V3.power]] at hw
  obtain ⟨c, hp, hu⟩ := hw.relaxation hc
  refine ⟨c,hp,?_⟩
  intro T t f h ht hi hi'
  have hh : h 0 ≤ H + 1 := by linarith
  refine ⟨ht.level hc hh hi', ?_⟩
  simpa using hu ht hh le_rfl hi'.2 hi'.1

theorem zeroInitial {B : V3.Kernel} {f : ℝ → Density d} {h : ℝ → ℝ} {T t : ℝ}
    (hf : EntropyTrajectory B f h 0 T) (h0 : h 0 = 0) (ht : t ∈ Icc 0 T) :
    h t = 0 ∧ ∀ H : ℝ, 0 < H → Gas H (f t) := by
  constructor
  · exact le_antisymm ((hf.decreasing ⟨le_rfl,hf.order⟩ ht ht.1).trans_eq h0)
      (hf.positive t ht)
  exact fun _ hp => hf.level hp (h0.trans_le hp.le) ht

#print axioms decayFromSublevel
#print axioms zeroInitial
end P23081.Alignment
