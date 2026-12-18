import CriticalOrders
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {s H₀ η a M : ℝ} {b : ℝ → ℝ}

theorem inverse_failure (hs : 2 < s) (ha : PowerAngular 3 b (angularExponent s))
    (h₀ : 0 < H₀) (q : ℝ) :
    ¬ Controls {f : Density 3 | Gas H₀ f} (product (kineticExponent s) b) (bracket q) := by
  obtain ⟨hg,_,_,_,hk⟩ := inverse_exponents hs
  rw [ha.count_law.sublevel_power hg h₀]
  exact fun h => (not_le_of_gt (lt_trans hk (by norm_num : (1:ℝ) < 2))) h.1

theorem inverse_moment (hs : 2 < s) (ha : PowerAngular 3 b (angularExponent s))
    (h₀ : 0 < H₀) (hx : 0 < a) (he : 0 < η) (hu : η ≤ 2)
    (hcap : η = 2 → a < 1/2) (hM : moment a η (maxwell (d:=3)) < ENNReal.ofReal M)
    (q : ℝ) :
    Controls {f : Density 3 | expGas H₀ a η M f} (product (kineticExponent s) b) (bracket q) ↔
      q ≤ inverseGain s η := by
  rw [ha.count_law.expo_power (inverse_exponents hs).1 h₀ hx he hu hcap hM,inverse_index hs]

theorem inverse_strong (hs : 2 < s) (ha : PowerAngular 3 b (angularExponent s))
    (h₀ : 0 < H₀) (hx : 0 < a) (he : 0 < η) (hu : η ≤ 2)
    (hcap : η = 2 → a < 1/2) (hM : moment a η (maxwell (d:=3)) < ENNReal.ofReal M) :
    Controls {f : Density 3 | expGas H₀ a η M f} (product (kineticExponent s) b) (power 0) ↔
      criticalOrder s ≤ η := by
  rw [show power 0 = bracket 0 by ext x; simp [power,bracket],
    inverse_moment hs ha h₀ hx he hu hcap hM,inverse_zero hs]

theorem inverse_capped_three (ha : PowerAngular 3 b (angularExponent 3))
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {F : ℝ → V} {m L : ℝ} (hm : 0 < m) (hm' : m < 1) (hl : 1 < L)
    (hc : ContinuousOn F (Ioi 0)) :
    Controls (boundedRatios m L F) (product (kineticExponent 3) b) (power 0) := by
  have hs : SharpLaw 3 b (angularExponent 3) 0 :=
    ⟨ha.toAngular,Or.inr ⟨ha,by norm_num [angularExponent]⟩⟩
  rw [show power 0 = logWeight 0 0 by ext x; simp [logWeight,power],
    hs.bounded_threshold (inverse_exponents (by norm_num : (2:ℝ)<3)).1 hm hm' hl hc]
  norm_num [kineticExponent,angularExponent]

end P23081.V3

