import SpatialBase
open MeasureTheory Real Set Filter
open scoped Classical
namespace P23081
variable {s : ℕ} {d t M : ℝ} {p q : TreeField}
variable {x : GasTuple s} {Y : ℝ → GasTuple s} {L : Set (GasTuple s)} {i : Fin s} {w : R3}
variable {h : R3 → ℝ} {T e A B : ℝ} {f : GasField}

variable {v n : R3} {r : ℝ}
variable {l c U E : ℝ} {y : GasTuple s}
theorem spatialFactor (hl : l ≤ 3/2) (t : ℝ) (z w : R3) :
    l * freeCloud t z w ≤ spatialRadius * exp (-(3/8)*(1+‖w‖^2)) := by
  rw [cloudFormula,← mul_assoc]
  have ha : l*cloudConst ≤ (3/2)*cloudConst :=
    mul_le_mul_of_nonneg_right hl cloudConstPos.le
  have hh : -cloudY t z w/2 ≤ 3/8 + -(3/8)*(1+‖w‖^2) := by
    unfold cloudY
    nlinarith [sq_nonneg ‖z-t • w‖,sq_nonneg ‖w‖]
  refine (mul_le_mul ha (exp_le_exp.mpr hh) (exp_pos _).le
    (mul_nonneg (by norm_num) cloudConstPos.le)).trans ?_
  rw [exp_add,← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((le_add_of_nonneg_left zero_le_one).trans radiusIncrease) (exp_pos _).le

theorem spatialChild (hd : 0 ≤ d) (ht : 0 ≤ t) (hl : l ∈ Icc 0 (3/2:ℝ))
    (hn : ‖n‖ = 1) (x : GasTuple s) (i : Fin s) (w : R3) :
    spatialBase l t (attachParticle d x i w n) ≤
      spatialBase l t x * (spatialRadius * exp (-(3/8)*(1+‖w‖^2))) := by
  refine (mul_le_mul_of_nonneg_left (freeAttach hd ht hn x i w) (pow_nonneg hl.1 (s+1))).trans ?_
  rw [pow_succ,mul_mul_mul_comm]
  exact mul_le_mul_of_nonneg_left (spatialFactor hl.2 _ _ _) (spatialNonneg hl.1 _ x)

theorem broadChild (hn : ‖n‖ = 1) (d : ℝ) (x : GasTuple s) (i : Fin s) (w : R3) :
    broadBase (attachParticle d x i w n) =
      broadBase x * (spatialRadius * exp (-(3/8)*(1+‖w‖^2))) := by
  unfold broadBase treeCap decay
  rw [branchEnergy d x i w n hn,pow_succ,mul_zero,sub_zero,mul_add,exp_add]
  ring

theorem blendedChild (hd : 0 ≤ d) (ht : t ∈ Icc 0 spatialWindow) (hl : l ∈ Icc 0 (3/2:ℝ))
    (hm : 0 ≤ M) (hn : ‖n‖ = 1) (x : GasTuple s) (i : Fin s) (w : R3) :
    growing (blended l M t (attachParticle d x i w n)) (treeEnergy (attachParticle d x i w n)) t ≤
      growing (blended l M t x) (treeEnergy x) t * spatialRadius * exp (-(5/16)*‖w‖^2) := by
  have hb : blended l M t (attachParticle d x i w n) ≤
      blended l M t x * (spatialRadius * exp (-(3/8)*(1+‖w‖^2))) := by
    unfold blended
    rw [broadChild hn,add_mul,← mul_assoc M]
    exact add_le_add (spatialChild hd ht.1 hl hn x i w) le_rfl
  have he : -(3/8)*(1+‖w‖^2)+spatialSlope*t*(1+‖w‖^2) ≤ -(5/16)*‖w‖^2 := by
    nlinarith [mul_le_mul_of_nonneg_right (spatialSmall ht.2) (by positivity : 0 ≤ 1+‖w‖^2)]
  unfold growing
  rw [branchEnergy d x i w n hn,mul_add,exp_add]
  refine (mul_le_mul_of_nonneg_right hb (by positivity)).trans ?_
  have hh := mul_le_mul_of_nonneg_left (exp_le_exp.mpr he)
    (mul_nonneg (mul_nonneg (blendedNonneg hl.1 hm t x) (exp_pos (spatialSlope*t*treeEnergy x)).le)
      (zero_le_one.trans spatialRadiusOne))
  rw [exp_add] at hh
  exact le_trans (le_of_eq (by ring)) hh
end P23081
