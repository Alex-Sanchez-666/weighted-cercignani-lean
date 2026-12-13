import TiltMass
open MeasureTheory Real Set Filter
open scoped Classical
namespace P23081
variable {s : ℕ} {d t M : ℝ} {p q : TreeField}
variable {x : GasTuple s} {Y : ℝ → GasTuple s} {L : Set (GasTuple s)} {i : Fin s} {w : R3}
variable {h : R3 → ℝ} {T e A B : ℝ} {f : GasField}

variable {v n : R3} {r : ℝ}
variable {l c U E : ℝ} {y : GasTuple s}
variable {a b u : ℝ}

theorem tiltOneBound (ha : a ∈ Icc 0 (1/8:ℝ)) (t : ℝ) (z : GasState) :
    tiltOne a t z ≤ gasSection freeCloud t z +
      a * (4 * cloudConst * exp (1/8) * gasMajor t z) := by
  have hh := mul_le_mul_of_nonneg_left (expIncrement (a*gasWeight t z))
    (show 0 ≤ gasSection freeCloud t z from (freePositive _ _ _).le)
  have hm := mul_le_mul_of_nonneg_left (tiltMajor ha.2 t z) ha.1
  unfold tiltOne at hm ⊢
  linarith

theorem tiltOneInt (ha : a ∈ Icc 0 (1/8:ℝ)) (t : ℝ) :
    Integrable (tiltOne a t) ∧ (∫ z, tiltOne a t z) ≤ exp (a*tiltCost) := by
  have hm : Measurable (tiltOne a t) := by
    unfold tiltOne gasWeight cloudY gasSection freeCloud M gaussian
    fun_prop
  have hi := ((gasMajorIntegral t).1.const_mul (4*cloudConst*exp (1/8))).const_mul a
  have hj := (freeMassInt t).1.add hi
  have hh : Integrable (tiltOne a t) := by
    refine hj.mono' hm.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs,abs_of_pos (show 0 < tiltOne a t z from mul_pos (freePositive _ _ _) (exp_pos _))]
    exact tiltOneBound ha t z
  refine ⟨hh,(integral_mono hh hj (tiltOneBound ha t)).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add (freeMassInt t).1 hi,(freeMassInt t).2,integral_const_mul,
    integral_const_mul,(gasMajorIntegral t).2,add_comm]
  exact add_one_le_exp _

theorem tiltIntegralBound (ha : a ∈ Icc 0 (1/8:ℝ)) (t : ℝ) (s : ℕ) :
    Integrable (tiltTuple a t : GasTuple s → ℝ) ∧
      (∫ x : GasTuple s, tiltTuple a t x) ≤ exp (s * (a*tiltCost)) := by
  have he : (tiltTuple a t : GasTuple s → ℝ) = fun x => ∏ i, tiltOne a t (x i) :=
    funext (tiltProd a t)
  rw [he]
  obtain ⟨hi,hb⟩ := tiltOneInt ha t
  refine ⟨Integrable.fintype_prod (f := fun _ : Fin s => tiltOne a t) (fun _ => hi),?_⟩
  change (∫ x : GasTuple s, ∏ i, tiltOne a t (x i) ∂Measure.pi (fun _ => volume)) ≤ _
  rw [integral_fintype_prod_eq_pow (tiltOne a t),Fintype.card_fin,exp_nat_mul]
  exact pow_le_pow_left₀ (integral_nonneg fun z =>
    (show 0 ≤ tiltOne a t z from mul_nonneg (freePositive _ _ _).le (exp_pos _).le)) hb _

theorem energyWeight (t : ℝ) (x : GasTuple s) : treeEnergy x ≤ tupleWeight t x := by
  apply Finset.sum_le_sum
  intro i _
  unfold gasWeight cloudY
  linarith [sq_nonneg ‖(x i).1-t • (x i).2‖]

theorem growingTilt (hl : 1 ≤ l) (ht : 0 ≤ t) (ha : log l + spatialSlope*t ≤ a)
    (x : GasTuple s) : growing (spatialBase l t x) (treeEnergy x) t ≤ tiltTuple a t x := by
  have hn := (treeEnergyNonneg x).trans (energyWeight t x)
  have he : (s:ℝ)*log l + spatialSlope*t*treeEnergy x ≤ a*tupleWeight t x := by
    linarith [mul_le_mul_of_nonneg_right (tupleWeightLower x t) (log_nonneg hl),
      mul_le_mul_of_nonneg_left (energyWeight t x) (mul_nonneg spatialSlopePos.le ht),
      mul_le_mul_of_nonneg_right ha hn]
  unfold growing spatialBase tiltTuple
  rw [mul_comm (l^s),mul_assoc,← exp_log (pow_pos (zero_lt_one.trans_le hl) s),← exp_add,log_pow]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr he)
    (Finset.prod_nonneg fun _ _ => (freePositive _ _ _).le)
end P23081
