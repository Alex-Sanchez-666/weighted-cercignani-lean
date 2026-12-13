import RowPenalty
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

noncomputable def pairFlow (a t : ℝ) (x y : GasTuple s) :=
  growing (pairWeight a t x y) (treeEnergy x) t

theorem pairFlowPos (a t : ℝ) (x y : GasTuple s) : 0 < pairFlow a t x y :=
  mul_pos (pairWeightPos _ _ _ _) (exp_pos _)

theorem pairFlowLower (ht : 0 ≤ t) (a : ℝ) (x y : GasTuple s) :
    pairWeight a t x y ≤ pairFlow a t x y :=
  growingLower (pairWeightPos _ _ _ _).le (treeEnergyNonneg x) ht

theorem pairFlowChild (hd : 0 ≤ d) (ht : t ∈ Icc 0 spatialWindow)
    (ha : a ≤ 1/8) (hn : ‖n‖ = 1) (x y : GasTuple s) (i : Fin s) (w : R3) :
    pairFlow a t (attachParticle d x i w n) (attachParticle 0 y i w n) ≤
      pairFlow a t x y * spatialRadius * exp (-(5/16)*‖w‖^2) := by
  have hb := pairWeightChild hd ht.1 hn ha x y i w
  have he : -(3/8)*(1+‖w‖^2)+spatialSlope*t*(1+‖w‖^2) ≤ -(5/16)*‖w‖^2 := by
    nlinarith [mul_le_mul_of_nonneg_right (spatialSmall ht.2) (by positivity : 0 ≤ 1+‖w‖^2)]
  unfold pairFlow growing
  rw [branchEnergy d x i w n hn,mul_add,exp_add]
  refine (mul_le_mul_of_nonneg_right hb (by positivity)).trans ?_
  have hh := mul_le_mul_of_nonneg_left (exp_le_exp.mpr he)
    (mul_nonneg (mul_nonneg (pairWeightPos a t x y).le (exp_pos (spatialSlope*t*treeEnergy x)).le)
      (zero_le_one.trans spatialRadiusOne))
  rw [exp_add] at hh
  exact le_trans (le_of_eq (by ring)) hh

theorem pairFlowFree (a t r : ℝ) (x y : GasTuple s) :
    pairFlow a r (freeTrack t x r) (freeTrack t y r) =
      growing (pairWeight a t x y) (treeEnergy x) r := by
  unfold pairFlow
  rw [pairWeightFree]
  rfl

theorem pairFlowHigh (ht : 0 ≤ t) (ha : u ≤ a) (hv : SameVel x y)
    (he : E ≤ treeEnergy x) :
    pairWeight u t x y ≤ exp (-(a-u)*E) * pairFlow a t x y := by
  have hh : treeEnergy x = treeEnergy y := Finset.sum_congr rfl fun i _ => by rw [hv i]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (pairFlowLower ht a x y) (exp_pos _).le)
  rw [pairWeight,pairWeight,mul_add]
  exact add_le_add (tiltHigh ha t he) (tiltHigh ha t (he.trans_eq hh))

theorem speedEnergy (x : GasTuple s) (i : Fin s) : ‖(x i).2‖^2 ≤ treeEnergy x :=
  (le_add_of_nonneg_left zero_le_one).trans
    (Finset.single_le_sum (f := fun j => 1+‖(x j).2‖^2) (fun _ _ => by positivity) (Finset.mem_univ i))

theorem pairChildCost (hd : 0 ≤ d) (ht : t ∈ Icc 0 spatialWindow)
    (ha : a ≤ 1/8) (hn : ‖n‖ = 1) (hH : 0 ≤ H)
    (hg : |coupledGap f d t (attachParticle d x i w n) (attachParticle 0 y i w n)| ≤
      H * pairFlow a t (attachParticle d x i w n) (attachParticle 0 y i w n)) :
    |inner ℝ ((x i).2-w) n * coupledGap f d t (attachParticle d x i w n) (attachParticle 0 y i w n)| ≤
      H * ((1+‖(x i).2‖^2)*(pairFlow a t x y*spatialRadius)) * gasPartner w := by
  rw [abs_mul]
  have hh := hg.trans (mul_le_mul_of_nonneg_left (pairFlowChild hd ht ha hn x y i w) hH)
  refine (mul_le_mul (branchFlux (x i).2 w n hn) hh (abs_nonneg _)
    (mul_nonneg (by positivity) (speed_pos _).le)).trans_eq ?_
  unfold gasPartner; ring
end P23081
