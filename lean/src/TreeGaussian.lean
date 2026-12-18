import TreeIteration
open MeasureTheory Real Set Filter
namespace P23081
variable {s : ℕ} {t c : ℝ}

noncomputable def treeRadius := 1 + (3/2)*cloudConst*exp (3/8)
noncomputable def treeSlope := 1 + 2*treeRadius*treeRate
noncomputable def treeWindow := (1/16)/treeSlope

theorem treeRadiusOne : 1 ≤ treeRadius := by
  unfold treeRadius
  have := cloudConstPos
  exact le_add_of_nonneg_right (by positivity)

theorem treeSlopePos : 0 < treeSlope := by
  unfold treeSlope
  have := treeRateNonneg
  have : 0 < treeRadius := lt_of_lt_of_le zero_lt_one treeRadiusOne
  positivity

theorem treeWindowPos : 0 < treeWindow := div_pos (by norm_num) treeSlopePos

theorem treeWindowSmall (ht : t ≤ treeWindow) : treeSlope*t ≤ 1/16 :=
  (le_div_iff₀' treeSlopePos).mp ht

theorem treeFactor (ht : 0 ≤ t) (z : GasState) :
    3/2 * gasSection freeCloud t z ≤
      treeRadius * exp (-decay (treeSlope*t)*(1+‖z.2‖^2)) := by
  rw [gasSection,cloudFormula,← mul_assoc]
  have hh : -cloudY t z.1 z.2/2 ≤ 3/8 + -decay (treeSlope*t)*(1+‖z.2‖^2) := by
    unfold cloudY decay
    nlinarith [sq_nonneg ‖z.1-t • z.2‖,sq_nonneg ‖z.2‖,
      mul_nonneg (mul_nonneg treeSlopePos.le ht) (show 0 ≤ 1+‖z.2‖^2 by positivity)]
  refine (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hh)
    (mul_nonneg (by norm_num) cloudConstPos.le)).trans ?_
  rw [exp_add,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (exp_pos _).le

theorem treeGaussian (ht : 0 ≤ t) (x : GasTuple s) :
    (3/2:ℝ)^s * tupleDensity freeCloud t x ≤
      treeCap treeRadius treeSlope t (treeEnergy x) s := by
  have hh := Finset.prod_le_prod (s := Finset.univ)
    (fun i _ => mul_nonneg (by norm_num : (0:ℝ) ≤ 3/2) (freePositive t (x i).1 (x i).2).le)
    (fun i _ => treeFactor ht (x i))
  simp only [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    ← exp_sum,← Finset.mul_sum] at hh
  exact hh

theorem capCeiling (ht : t ≤ treeWindow) (x : GasTuple s) :
    treeCap treeRadius treeSlope t (treeEnergy x) s ≤ treeRadius^s := by
  have hr := zero_le_one.trans treeRadiusOne
  exact mul_le_of_le_one_right (pow_nonneg hr s) (exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr
      (by linarith [decayLower (treeWindowSmall ht)])) (treeEnergyNonneg x)))
end P23081
