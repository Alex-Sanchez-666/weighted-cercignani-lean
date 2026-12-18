import TiltContact
open MeasureTheory Real Set Filter
open scoped Classical
namespace P23081
variable {s : ℕ} {d t M : ℝ} {p q : TreeField}
variable {x : GasTuple s} {Y : ℝ → GasTuple s} {L : Set (GasTuple s)} {i : Fin s} {w : R3}
variable {h : R3 → ℝ} {T e A B : ℝ} {f : GasField}

variable {v n : R3} {r : ℝ}
variable {l c U E : ℝ} {y : GasTuple s}
variable {a b u : ℝ}

theorem PositionGap.symm (hxy : PositionGap b x y) : PositionGap b y x :=
  ⟨fun i => (hxy.1 i).symm,fun i => by rw [norm_sub_rev]; exact hxy.2 i⟩

theorem PositionGap.weight (hxy : PositionGap b x y) (hb : b ∈ Icc 0 1) :
    tupleWeight 0 y ≤ tupleWeight 0 x + 2*b*tupleWeight 0 x := by
  unfold tupleWeight
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have hh : ‖(y i).1‖ ≤ ‖(x i).1‖+b := by
    have hj := (abs_le.mp (abs_norm_sub_norm_le (x i).1 (y i).1)).1
    linarith [hxy.2 i]
  have hu := pow_le_pow_left₀ (norm_nonneg _) hh 2
  simp only [gasWeight,cloudY,zero_smul,sub_zero,hxy.1 i]
  nlinarith [mul_le_mul_of_nonneg_left (sq_nonneg (‖(x i).1‖-1)) hb.1,
    mul_nonneg hb.1 (sq_nonneg ‖(y i).2‖),mul_le_mul_of_nonneg_left hb.2 hb.1,
    mul_nonneg hb.1 (sq_nonneg ‖(x i).1‖)]

theorem CloudWindow.perturbProduct (hw : CloudWindow h T e A B f) (x : GasTuple s) :
    tupleDensity f 0 x = tupleDensity freeCloud 0 x * ∏ i, perturb h e (x i).2 := by
  unfold tupleDensity
  rw [← Finset.prod_mul_distrib]
  simp only [gasSection,hw.atZero,freeCloud,zero_smul,sub_zero]

theorem CloudWindow.shiftRatio (hw : CloudWindow h T e A B f)
    (hxy : PositionGap b x y) (hb : b ∈ Icc 0 1) :
    tupleDensity f 0 x * exp (-(b*tupleWeight 0 x)) ≤ tupleDensity f 0 y := by
  have hn : 0 ≤ ∏ i, perturb h e (x i).2 := Finset.prod_nonneg fun i _ => by
    unfold perturb; linarith [(abs_le.mp (hw.small (x i).2)).1]
  have he : (∏ i, perturb h e (y i).2) = ∏ i, perturb h e (x i).2 :=
    Finset.prod_congr rfl fun i _ => congrArg _ (hxy.1 i).symm
  rw [hw.perturbProduct,hw.perturbProduct,he,mul_right_comm,freeWeightForm,freeWeightForm,← exp_add]
  exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith [hxy.weight hb])) hn

theorem CloudWindow.shiftLoss (hw : CloudWindow h T e A B f)
    (hxy : PositionGap b x y) (hb : b ∈ Icc 0 1) :
    tupleDensity f 0 x - tupleDensity f 0 y ≤ b * (tupleWeight 0 x * tupleDensity f 0 x) := by
  have hh := mul_le_mul_of_nonneg_left (add_one_le_exp (-(b*tupleWeight 0 x)))
    (hw.tuplePositive (left_mem_Icc.mpr hw.time.pos.le) x).le
  linarith [hw.shiftRatio hxy hb]

theorem spatialTilt (hl : 1 ≤ l) (ha : log l ≤ a) (t : ℝ) (x : GasTuple s) :
    spatialBase l t x ≤ tiltTuple a t x := by
  have he : (s:ℝ)*log l ≤ a*tupleWeight t x :=
    (mul_le_mul_of_nonneg_right (tupleWeightLower x t) (log_nonneg hl)).trans
      (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right ha ((treeEnergyNonneg x).trans (energyWeight _ _)))
  unfold spatialBase tiltTuple
  rw [mul_comm,← exp_log (pow_pos (zero_lt_one.trans_le hl) s),log_pow]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr he) (Finset.prod_nonneg fun _ _ => (freePositive _ _ _).le)

theorem tiltAbsorb (ha : a < u) (t : ℝ) (x : GasTuple s) :
    tupleWeight t x * tiltTuple a t x ≤ (u-a)⁻¹ * tiltTuple u t x := by
  rw [le_inv_mul_iff₀ (sub_pos.mpr ha),← mul_assoc]
  refine (mul_le_mul_of_nonneg_right (show (u-a)*tupleWeight t x ≤ exp ((u-a)*tupleWeight t x) by
    linarith [add_one_le_exp ((u-a)*tupleWeight t x)]) (tiltPos _ _ _).le).trans_eq ?_
  rw [tiltForm,tiltForm,← exp_add]
  congr 1; ring
end P23081
