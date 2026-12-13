import DiameterPower
open MeasureTheory Real Set Filter
open scoped Classical
namespace P23081
variable {s : ℕ} {d t M : ℝ} {p q : TreeField}
variable {x : GasTuple s} {Y : ℝ → GasTuple s} {L : Set (GasTuple s)} {i : Fin s} {w : R3}
variable {h : R3 → ℝ} {T e A B : ℝ} {f : GasField}

variable {v n : R3} {r : ℝ}
variable {l c U E : ℝ} {y : GasTuple s}
variable {a b u : ℝ}
variable {η ρ R K D H : ℝ} {S : Set (R3 × R3)}
variable {N k : ℕ}
open Metric
variable {z : ℝ}

open scoped Topology

def PhysicalPower (f : GasField) (T d : ℝ) : Prop :=
  ∀ t ∈ Icc 0 T, ∀ s : ℕ, (s:ℝ) ≤ |log d| →
    (∫ x : GasTuple s, |physicalSeries f d t x - tupleDensity f t x|) ≤ d^diameterPower

theorem CloudWindow.physicalPower (hw : CloudWindow h T e A B f) (hp : GasProfile h)
    (hb : ∀ v, perturb h e v ≤ l) (hu : T ≤ spatialWindow)
    (hl : l ∈ Icc 1 (3/2:ℝ)) (hr : log l + spatialSlope*T ≤ a/2)
    (ha : a ∈ Ioc 0 (1/32:ℝ)) (hm : 256*a*tiltCost ≤ 1)
    (hd : 0 < d) (hz : PowerRoom l a (d^diameterPower))
    (hc : (excludedCoeff+1)*d^diameterPower ≤ 1) : PhysicalPower f T d := by
  intro t ht s hs
  have hs' : (s:ℝ) ≤ |log ((d^diameterPower)^128)| := by rwa [diameterRoot hd]
  rcases ht.1.eq_or_lt with he | he
  · subst t
    refine (hw.physicalZero hp hd s).trans ?_
    simpa only [diameterRoot hd] using scaleInitial hz.size hc hs'
  simpa only [diameterRoot hd] using hw.scalePhysical hp hb le_rfl hu hl hr ha hm hz ⟨he,ht.2⟩ hs'

theorem powerParameters :
    ∃ a l U : ℝ, a ∈ Ioc 0 (1/32:ℝ) ∧ 256*a*tiltCost ≤ 1 ∧
      l ∈ Ioc 1 (3/2:ℝ) ∧ U ∈ Ioc 0 spatialWindow ∧ log l + spatialSlope*U ≤ a/2 := by
  have h := tiltCostNonneg
  let a : ℝ := min (1/32) (1/(256*(tiltCost+1)))
  have ha : 0 < a := by unfold a; positivity
  have hb : a ≤ 1/32 := min_le_left _ _
  have hh := (le_div_iff₀ (by positivity : 0 < 256*(tiltCost+1))).mp
    (show a ≤ 1/(256*(tiltCost+1)) from min_le_right _ _)
  have hu := spatialWindowPos
  have hv := spatialSlopePos
  refine ⟨a,1+a/4,min spatialWindow (a/4/spatialSlope),⟨ha,hb⟩,by linarith,
    ⟨by linarith,by linarith⟩,⟨by positivity,min_le_left _ _⟩,?_⟩
  have he := (le_div_iff₀' hv).mp (min_le_right spatialWindow (a/4/spatialSlope))
  linarith [log_le_sub_one_of_pos (by positivity : 0 < 1+a/4)]
end P23081
