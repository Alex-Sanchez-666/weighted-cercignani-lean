import PairFlow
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

structure GapScale (d U l a η ρ R K : ℝ) (N : ℕ) : Prop where
  diam : 0 < d
  short : U ≤ spatialWindow
  amp : l ∈ Icc 1 (3/2:ℝ)
  room : log l + spatialSlope*U ≤ a/2
  tilt : a ∈ Ioc 0 (1/8:ℝ)
  speed : 0 < η
  sep : 0 < ρ
  cutoff : 0 < R
  small : d*(4*R) < (ρ-2*d)*η
  depth : (N:ℝ)*d ≤ 1
  charge : 0 ≤ K
  cost : bandCost R η * surface univ + N * branchCost R η ρ ≤ ENNReal.ofReal K

noncomputable def gapLoss (d l a η ρ R K : ℝ) (N : ℕ) :=
  exp (-(a-a/2)*R^2) + (N*excludedCoeff*d + (N*d)*(a-log l)⁻¹) +
    R^2*spatialRadius * (4*K + treeRate * (N^2*(4*ρ/η)))

noncomputable def gapRate (d l a η ρ R K : ℝ) (N k : ℕ) :=
  2*gapLoss d l a η ρ R K N + (1/2:ℝ)^k

def GapEstimate (f : GasField) (d U a η H : ℝ) (N k : ℕ) :=
  ∀ s, s+k ≤ N → ∀ t ∈ Ioc 0 U, ∀ x y : GasTuple s,
    x ∈ deepDomain d s t → ClearPast d η t x → PositionGap (s*d) x y →
    |coupledGap f d t x y| ≤ H * pairFlow a t x y

theorem GapScale.slack (g : GapScale d U l a η ρ R K N) (ht : 0 ≤ U) : log l < a := by
  linarith [g.room,g.tilt.1,mul_nonneg spatialSlopePos.le ht]

theorem GapScale.loss (g : GapScale d U l a η ρ R K N) (ht : 0 ≤ U) :
    exp (-(a-a/2)*R^2) ≤ gapLoss d l a η ρ R K N := by
  have := g.charge
  have := g.sep
  have := g.speed
  have := g.diam
  have := excludedPos
  have := treeRateNonneg
  have := zero_lt_one.trans_le spatialRadiusOne
  have := sub_pos.mpr (g.slack ht)
  unfold gapLoss
  exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))

theorem GapScale.rate (g : GapScale d U l a η ρ R K N) (ht : 0 ≤ U) (k : ℕ) :
    exp (-(a-a/2)*R^2) ≤ gapRate d l a η ρ R K N k := by
  unfold gapRate
  linarith [g.loss ht,exp_pos (-(a-a/2)*R^2),show 0 ≤ (1/2:ℝ)^k by positivity]

theorem gapRateStep (d l a η ρ R K : ℝ) (N k : ℕ) :
    gapRate d l a η ρ R K N (k+1) =
      gapLoss d l a η ρ R K N + gapRate d l a η ρ R K N k / 2 := by
  unfold gapRate; rw [pow_succ]; ring

theorem GapScale.basic (g : GapScale d U l a η ρ R K N) (hw : CloudWindow h T e A B f)
    (hp : GasProfile h) (hb : ∀ v, perturb h e v ≤ l) (hU : U ≤ T)
    (ht : t ∈ Ioc 0 U) (hx : x ∈ deepDomain d s t) (y : GasTuple s) :
    |coupledGap f d t x y| ≤ pairWeight (a/2) t x y :=
  hw.tiltGap hp g.diam g.amp hb ⟨ht.1.le,ht.2.trans hU⟩ (ht.2.trans g.short)
    ((add_le_add le_rfl (mul_le_mul_of_nonneg_left ht.2 spatialSlopePos.le)).trans g.room) hx y

theorem GapScale.high (g : GapScale d U l a η ρ R K N) (hw : CloudWindow h T e A B f)
    (hp : GasProfile h) (hb : ∀ v, perturb h e v ≤ l) (hU : U ≤ T)
    (ht : t ∈ Ioc 0 U) (hx : x ∈ deepDomain d s t) (hv : SameVel x y)
    (he : R^2 ≤ treeEnergy x) (hH : exp (-(a-a/2)*R^2) ≤ H) :
    |coupledGap f d t x y| ≤ H * pairFlow a t x y :=
  (g.basic hw hp hb hU ht hx y).trans ((pairFlowHigh ht.1.le (by linarith [g.tilt.1]) hv he).trans
    (mul_le_mul_of_nonneg_right hH (pairFlowPos _ _ _ _).le))
end P23081
