import ScaleTotal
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

structure PowerRoom (l a z : ℝ) : Prop where
  size : z ∈ Ioc 0 ((1/1024:ℝ)^2)
  cost : scaleCoeff*z ≤ 1
  risk : riskCoeff*z ≤ 1
  tail : 16*z ≤ a/2
  loss : scaleLossCoeff l a*z ≤ 1
  mass : (1/8*tiltCost+16)*z ≤ 1/16

theorem CloudWindow.scalePhysical (hw : CloudWindow h T e A B f) (hp : GasProfile h)
    (hb : ∀ v, perturb h e v ≤ l) (hU : U ≤ T) (hu : U ≤ spatialWindow)
    (hl : l ∈ Icc 1 (3/2:ℝ)) (hr : log l + spatialSlope*U ≤ a/2)
    (ha : a ∈ Ioc 0 (1/32:ℝ)) (hm : 256*a*tiltCost ≤ 1)
    (hz : PowerRoom l a z) (ht : t ∈ Ioc 0 U) (hs : (s:ℝ) ≤ |log (z^128)|) :
    (∫ x : GasTuple s, |physicalSeries f (z^128) t x - tupleDensity f t x|) ≤ z := by
  have h0 := hz.size.1
  have h1 : z ∈ Ioc 0 1 := ⟨h0,by linarith [hz.size.2]⟩
  have h2 : z ∈ Ioc 0 (1/16:ℝ) := ⟨h0,by linarith [hz.size.2]⟩
  let k := scaleDepth (z^128)
  have hk : (s:ℝ) ≤ k := hs.trans (Nat.le_ceil _)
  have hsk : s ≤ k := by exact_mod_cast hk
  have hn : (↑(2*k):ℝ) ≤ z⁻¹ := scaleDepthBound hz.size
  have g := scaleChoice h2 hn hz.cost hu hl hr ⟨ha.1,by linarith [ha.2]⟩
  have u0 := ht.1.le.trans ht.2
  refine (g.physicalGap hw hp hb hU (by linarith [ha.2]) ht
    (show s+k ≤ 2*k by omega)).trans ?_
  have hpos := (exp_pos _).le.trans (g.rate u0 k)
  refine scaleTotal h2 hpos ?_ (riskChargePos _ _ _) (scaleRisk h1 hz.risk)
    (le_trans (by exact_mod_cast (show s ≤ 2*k by omega)) hn)
    (scaleMass h1 hs ha.1.le hm) ha.2 hz.mass
  have he : (1/2:ℝ)^k ≤ z^16 := scaleRemainder h1
  unfold gapRate
  linarith only [scaleLoss h1 hn (g.slack u0) hz.tail hz.loss,he,
    pow_le_pow_of_le_one h0.le h1.2 (by decide : 13 ≤ 16)]
end P23081
