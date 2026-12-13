import GapScale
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

theorem GapScale.crude (g : GapScale d U l a η ρ R K N) (hw : CloudWindow h T e A B f)
    (hp : GasProfile h) (hb : ∀ v, perturb h e v ≤ l) (hU : U ≤ T)
    (ht : t ∈ Ioc 0 U) (hx : x ∈ deepDomain d s t) (y : GasTuple s) :
    |coupledGap f d t x y| ≤ pairFlow a t x y := by
  refine (g.basic hw hp hb hU ht hx y).trans (le_trans ?_ (pairFlowLower ht.1.le a x y))
  have hh (z : GasTuple s) : tiltTuple (a/2) t z ≤ tiltTuple a t z := by
    simpa using tiltHigh (show a/2 ≤ a by linarith [g.tilt.1]) t (treeEnergyNonneg z)
  exact add_le_add (hh x) (hh y)

theorem GapScale.childControl (g : GapScale d U l a η ρ R K N) (hw : CloudWindow h T e A B f)
    (hp : GasProfile h) (hb : ∀ v, perturb h e v ≤ l) (hU : U ≤ T)
    (hH : exp (-(a-a/2)*R^2) ≤ H) (ih : GapEstimate f d U a η H N k)
    (hs : s + (k+1) ≤ N) (ht : t ∈ Ioc 0 U) (hc : ClearPast d η t x)
    (hv : PositionGap (s*d) x y) (he : treeEnergy x ≤ R^2)
    (hn : ‖n‖ = 1) (hx : attachParticle d x i w n ∈ deepDomain d (s+1) t)
    (hz : x ∈ permitted ρ s) (ho : (n,w) ∉ branchException d η R x i) :
    |coupledGap f d t (attachParticle d x i w n) (attachParticle 0 y i w n)| ≤
      H * pairFlow a t (attachParticle d x i w n) (attachParticle 0 y i w n) := by
  have hh := hv.child g.diam.le i w hn
  by_cases hl : ‖w‖ ≤ R
  · have ha (j : Fin s) : ‖(x j).2‖ ≤ R := by nlinarith [speedEnergy x j,g.cutoff]
    refine ih (s+1) (by omega) t ht _ _ hx (hc.extend g.diam g.speed hn hz g.small ha hl ho) ?_
    simpa only [Nat.cast_add,Nat.cast_one,add_mul,one_mul] using hh
  apply g.high hw hp hb hU ht hx hh.1 _ hH
  rw [branchEnergy d x i w n hn]
  nlinarith [treeEnergyNonneg x,g.cutoff]

theorem GapScale.row (g : GapScale d U l a η ρ R K N) (hw : CloudWindow h T e A B f)
    (hp : GasProfile h) (hb : ∀ v, perturb h e v ≤ l) (hU : U ≤ T)
    (hH : exp (-(a-a/2)*R^2) ≤ H) (ih : GapEstimate f d U a η H N k)
    (hs : s + (k+1) ≤ N) (ht : t ∈ Ioc 0 U) (hc : ClearPast d η t x)
    (hv : PositionGap (s*d) x y) (he : treeEnergy x ≤ R^2)
    (hx : TraceChildren d t x) (i : Fin s) :
    |gapRow f d t x y i| ≤ (1+‖(x i).2‖^2) * (pairFlow a t x y*spatialRadius) *
      (H*treeRate + 4*K + if x ∈ permitted ρ s then 0 else treeRate) := by
  let C := (1+‖(x i).2‖^2) * (pairFlow a t x y*spatialRadius)
  have hC : 0 ≤ C := mul_nonneg (by positivity) (mul_nonneg (pairFlowPos _ _ _ _).le
    (zero_le_one.trans spatialRadiusOne))
  have h₀ := (exp_pos _).le.trans hH
  have hu : t ∈ Icc 0 spatialWindow := ⟨ht.1.le,ht.2.trans g.short⟩
  have hcost : (surface.prod volume) (branchException d η R x i) ≤ ENNReal.ofReal K := by
    refine (branchExceptionBound g.sep d η R x i).trans (le_trans ?_ g.cost)
    exact add_le_add le_rfl (mul_le_mul_right' (by exact_mod_cast (show s ≤ N by omega)) _)
  let J := H + if x ∈ permitted ρ s then 0 else 1
  have hJ : 0 ≤ J := add_nonneg h₀ (by split <;> norm_num)
  refine le_trans (rowPenalty (branchExceptionMeas d η R x i) g.charge hcost hC
    (mul_nonneg hJ hC) (g := fun w n => inner ℝ ((x i).2-w) n *
      coupledGap f d t (attachParticle d x i w n) (attachParticle 0 y i w n)) ?_) ?_
  · filter_upwards [hx i] with w h₁
    filter_upwards [h₁,surfaceUnit] with n hn hn'
    have hbase := g.crude hw hp hb hU ht hn (attachParticle 0 y i w n)
    constructor
    · simpa only [one_mul] using pairChildCost g.diam.le hu g.tilt.2 hn' zero_le_one
        (hbase.trans_eq (one_mul _).symm)
    intro ho
    apply pairChildCost g.diam.le hu g.tilt.2 hn' hJ
    unfold J
    split
    next hz =>
      rw [add_zero]
      exact g.childControl hw hp hb hU hH ih hs ht hc hv he hn' hn hz ho
    exact hbase.trans (le_mul_of_one_le_left (pairFlowPos _ _ _ _).le (le_add_of_nonneg_left h₀))
  unfold J C
  split <;> apply le_of_eq <;> ring
end P23081
