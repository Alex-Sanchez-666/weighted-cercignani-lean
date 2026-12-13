import PositionGap
open MeasureTheory Real Set Filter
open scoped Classical
namespace P23081
variable {s : ℕ} {d t M : ℝ} {p q : TreeField}
variable {x : GasTuple s} {Y : ℝ → GasTuple s} {L : Set (GasTuple s)} {i : Fin s} {w : R3}
variable {h : R3 → ℝ} {T e A B : ℝ} {f : GasField}

variable {v n : R3} {r : ℝ}
variable {y : GasTuple s} {a : ℝ}

theorem radialProductChange (hxy : PositionGap a x y) (S : Finset (Fin s)) :
    |(∏ i ∈ S, radialStart (x i).1) - ∏ i ∈ S, radialStart (y i).1| ≤ S.card * (2*a) := by
  have hb (v : R3) : |radialStart v| ≤ 1 := by
    rw [radialStart,abs_of_pos (exp_pos _)]
    exact exp_le_one_iff.mpr (by nlinarith)
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    let u := ∏ j ∈ S, radialStart (x j).1
    let v := ∏ j ∈ S, radialStart (y j).1
    have hv : |v| ≤ 1 := by
      unfold v
      rw [Finset.abs_prod]
      exact Finset.prod_le_one (fun _ _ => abs_nonneg _) (fun j _ => hb _)
    have hh := (radialChange (x i).1 (y i).1).trans (mul_le_mul_of_nonneg_left (hxy.2 i) (by norm_num))
    rw [Finset.prod_insert hi,Finset.prod_insert hi,Finset.card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
    change |radialStart (x i).1*u-radialStart (y i).1*v| ≤ _
    rw [show radialStart (x i).1*u-radialStart (y i).1*v =
      radialStart (x i).1*(u-v) + (radialStart (x i).1-radialStart (y i).1)*v by ring,add_mul,one_mul]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) (hb _)).trans ih
    rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) hv).trans hh

noncomputable def centeredTuple (x : GasTuple s) : GasTuple s := fun i => (0,(x i).2)

theorem CloudWindow.radialFactor (hw : CloudWindow h T e A B f) (x : GasTuple s) :
    tupleDensity f 0 x = tupleDensity f 0 (centeredTuple x) * ∏ i, radialStart (x i).1 := by
  unfold tupleDensity
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  simp only [gasSection,hw.atZero,centeredTuple,M,gaussian,norm_zero,ne_eq,OfNat.ofNat_ne_zero,
    not_false_eq_true,zero_pow,zero_div,neg_zero,exp_zero,mul_one,radialStart,neg_div]
  ring

theorem CloudWindow.centeredCap (hw : CloudWindow h T e A B f) (x : GasTuple s) :
    tupleDensity f 0 (centeredTuple x) ≤ treeCap treeRadius treeSlope 0 (treeEnergy x) s := by
  have hz := left_mem_Icc.mpr hw.time.pos.le
  have hu (z : GasState) : gasSection f 0 z ≤ 3/2 * gasSection freeCloud 0 z := by
    simp only [gasSection,hw.atZero,freeCloud,zero_smul,sub_zero]
    rw [mul_comm (3/2:ℝ)]
    apply mul_le_mul_of_nonneg_left _ (mul_pos (Mpos _) (Mpos _)).le
    unfold perturb
    linarith [(abs_le.mp (hw.small z.2)).2]
  refine le_trans ?_ (treeGaussian le_rfl (centeredTuple x))
  simpa only [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    tupleDensity] using Finset.prod_le_prod (s := Finset.univ)
      (fun i _ => (show 0 ≤ gasSection f 0 (centeredTuple x i) from hw.mild.nonneg 0 hz _ _))
      (fun i _ => hu (centeredTuple x i))

theorem CloudWindow.initialShift (hw : CloudWindow h T e A B f) (hxy : PositionGap a x y) :
    |tupleDensity f 0 x - tupleDensity f 0 y| ≤
      treeCap treeRadius treeSlope 0 (treeEnergy x) s * (s * (2*a)) := by
  have he : centeredTuple x = centeredTuple y := by
    funext i; simp only [centeredTuple,hxy.1 i]
  rw [hw.radialFactor x,hw.radialFactor y,← he,← mul_sub,abs_mul,
    abs_of_pos (hw.tuplePositive (left_mem_Icc.mpr hw.time.pos.le) _)]
  refine mul_le_mul (hw.centeredCap x) ?_ (abs_nonneg _) (treeCapNonneg (zero_le_one.trans treeRadiusOne) _ _ _ _)
  simpa only [Finset.card_univ,Fintype.card_fin] using radialProductChange hxy Finset.univ
end P23081
