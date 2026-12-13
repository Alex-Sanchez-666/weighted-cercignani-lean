import SpatialProduct
open MeasureTheory Real Set Filter
open scoped Classical
namespace P23081
variable {s : ℕ} {d t M : ℝ} {p q : TreeField}
variable {x : GasTuple s} {Y : ℝ → GasTuple s} {L : Set (GasTuple s)} {i : Fin s} {w : R3}
variable {h : R3 → ℝ} {T e A B : ℝ} {f : GasField}

variable {v n : R3} {r : ℝ}
variable {l c U E : ℝ} {y : GasTuple s}
variable {a b u : ℝ}

noncomputable def tiltOne (a t : ℝ) (z : GasState) :=
  gasSection freeCloud t z * exp (a * gasWeight t z)

noncomputable def tiltTuple (a t : ℝ) (x : GasTuple s) :=
  tupleDensity freeCloud t x * exp (a * tupleWeight t x)

noncomputable def tiltCost := 4 * cloudConst * exp (1/8) * majorMass

theorem tiltCostNonneg : 0 ≤ tiltCost :=
  mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) cloudConstPos.le) (exp_pos _).le) majorMassNonneg

theorem tiltProd (a t : ℝ) (x : GasTuple s) : tiltTuple a t x = ∏ i, tiltOne a t (x i) := by
  simp only [tiltTuple,tupleDensity,tupleWeight,tiltOne,Finset.prod_mul_distrib,← exp_sum,← Finset.mul_sum]

theorem tiltPos (a t : ℝ) (x : GasTuple s) : 0 < tiltTuple a t x :=
  mul_pos (Finset.prod_pos fun _ _ => freePositive _ _ _) (exp_pos _)

theorem tiltMeas (s : ℕ) (a t : ℝ) : Measurable (tiltTuple a t : GasTuple s → ℝ) := by
  unfold tiltTuple tupleDensity tupleWeight
  unfold gasWeight cloudY gasSection freeCloud M gaussian
  fun_prop

theorem expIncrement (u : ℝ) : exp u - 1 ≤ u * exp u := by
  have hh := mul_le_mul_of_nonneg_right (add_one_le_exp (-u)) (exp_pos u).le
  rw [← exp_add,neg_add_cancel,exp_zero] at hh
  linarith

theorem tiltMajor (ha : a ≤ 1/8) (t : ℝ) (z : GasState) :
    gasWeight t z * tiltOne a t z ≤ 4 * cloudConst * exp (1/8) * gasMajor t z := by
  let Y := cloudY t z.1 z.2
  have hy : 0 ≤ Y := cloudYNonneg _ _ _
  have he : 1+Y ≤ exp (Y/4) * 4 := by linarith [add_one_le_exp (Y/4)]
  have hu : -Y/2+a*(1+Y) + Y/4 ≤ 1/8 + -(1/8)*Y := by
    linarith [mul_le_mul_of_nonneg_right ha (by linarith : 0 ≤ 1+Y)]
  have hg : exp (-Y/2+a*(1+Y))*exp (Y/4) ≤ exp (1/8)*exp (-(1/8)*Y) := by
    rw [← exp_add,← exp_add]; exact exp_le_exp.mpr hu
  have hs : 1 ≤ speed z.2 ^ 2 := one_le_pow₀ (speed_one _)
  have hh := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he (exp_pos (-Y/2+a*(1+Y))).le) cloudConstPos.le
  rw [← mul_assoc (exp _) (exp _) 4] at hh
  have hh := hh.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hg (by norm_num : (0:ℝ) ≤ 4)) cloudConstPos.le)
  simp only [tiltOne,gasSection,cloudFormula,gasWeight,gasMajor]
  change (1+Y)*(cloudConst*exp (-Y/2)*exp (a*(1+Y))) ≤ _
  rw [mul_assoc cloudConst,← exp_add]
  refine le_trans (le_of_eq (by ring)) (hh.trans ?_)
  change _ ≤ _ * (speed z.2^2 * exp (-(1/8)*Y))
  nlinarith [mul_le_mul_of_nonneg_left hs (mul_nonneg (mul_nonneg cloudConstPos.le
    (exp_pos (1/8)).le) (exp_pos (-(1/8)*Y)).le)]
end P23081
