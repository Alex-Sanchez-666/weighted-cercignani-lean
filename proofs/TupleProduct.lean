import TupleRate
open MeasureTheory Real Set Filter
namespace P23081
abbrev GasTuple (s : ℕ) := Fin s → GasState
noncomputable def tupleDensity (f : GasField) (t : ℝ) {s : ℕ} (x : GasTuple s) :=
  ∏ i, gasSection f t (x i)
noncomputable def tupleWeight (t : ℝ) {s : ℕ} (x : GasTuple s) := ∑ i, gasWeight t (x i)
noncomputable def tupleMajor (t : ℝ) {s : ℕ} (x : GasTuple s) :=
  16*∏ i, tailConst*gasMajor t (x i)
noncomputable def tupleBase := 1+tailConst*majorMass

theorem tupleBaseOne : 1 ≤ tupleBase :=
  le_add_of_nonneg_right (mul_nonneg tailConstPos.le majorMassNonneg)

variable {s : ℕ} {T e A B t : ℝ} {h : R3 → ℝ} {f : GasField}

theorem tupleWeightLower (x : GasTuple s) (t : ℝ) : (s:ℝ) ≤ tupleWeight t x := by
  simpa [tupleWeight] using Finset.sum_le_sum (s := Finset.univ) (fun i => fun _ => weightOne t (x i))

theorem tupleMajorInt (s : ℕ) (t : ℝ) :
    Integrable (tupleMajor t : GasTuple s → ℝ) ∧
    (∫ x : GasTuple s, tupleMajor t x) ≤ 16*tupleBase^s := by
  have hi := (gasMajorIntegral t).1.const_mul tailConst
  refine ⟨(Integrable.fintype_prod (f := fun _ : Fin s => fun z => tailConst*gasMajor t z)
    (fun _ => hi)).const_mul 16,?_⟩
  change (∫ x : GasTuple s, 16*∏ i, tailConst*gasMajor t (x i) ∂Measure.pi (fun _ => volume)) ≤ _
  rw [integral_const_mul,integral_fintype_prod_eq_pow (fun z => tailConst*gasMajor t z),
    Fintype.card_fin,integral_const_mul,(gasMajorIntegral t).2]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg tailConstPos.le majorMassNonneg)
    (le_add_of_nonneg_left zero_le_one) _) (by norm_num)

theorem CloudWindow.tuplePositive (hw : CloudWindow h T e A B f) (ht : t ∈ Icc 0 T)
    (x : GasTuple s) : 0 < tupleDensity f t x :=
  Finset.prod_pos fun _ _ => hw.mild.strictPos hw.time hw.small ht _ _

theorem CloudWindow.tupleInt (hw : CloudWindow h T e A B f) (ht : t ∈ Icc 0 T) (s : ℕ) :
    Integrable (tupleDensity f t : GasTuple s → ℝ) :=
  Integrable.fintype_prod (f := fun _ : Fin s => gasSection f t) (fun _ => hw.sectionInt ht)

theorem tupleMass {f : GasField} {t : ℝ} (hm : (∫ z, gasSection f t z) = 1) (s : ℕ) :
    (∫ x : GasTuple s, tupleDensity f t x) = 1 := by
  change (∫ x : GasTuple s, ∏ i, gasSection f t (x i) ∂Measure.pi (fun _ => volume)) = _
  rw [integral_fintype_prod_eq_pow (gasSection f t),hm,one_pow]

theorem CloudWindow.tupleTail (hw : CloudWindow h T e A B f) (ht : t ∈ Icc 0 T)
    (x : GasTuple s) :
    exp (tupleWeight t x/16)*tupleDensity f t x ≤ tupleMajor t x/16 := by
  have hu (i : Fin s) : exp (gasWeight t (x i)/16)*gasSection f t (x i) ≤
      tailConst*gasMajor t (x i) := by
    refine le_trans ?_ (hw.tailPoint ht (x i))
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (exp_pos _).le (weightOne _ _))
      (hw.mild.nonneg t ht _ _)
  have hi := Finset.prod_le_prod (s := Finset.univ)
    (fun i _ => mul_nonneg (exp_pos _).le (show 0 ≤ gasSection f t (x i) from hw.mild.nonneg t ht _ _))
    (fun i _ => hu i)
  rw [Finset.prod_mul_distrib,← Real.exp_sum,← Finset.sum_div] at hi
  unfold tupleMajor
  rw [mul_div_cancel_left₀ _ (by norm_num : (16:ℝ) ≠ 0)]
  exact hi

theorem CloudWindow.tupleTailWeighted (hw : CloudWindow h T e A B f) (ht : t ∈ Icc 0 T)
    (x : GasTuple s) :
    exp (tupleWeight t x/32)*(tupleWeight t x/2)*tupleDensity f t x ≤ tupleMajor t x := by
  let w := tupleWeight t x
  have hh : w/2 ≤ 16*exp (w/32) := by linarith [add_one_le_exp (w/32)]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (exp_pos (w/32)).le)
    (hw.tuplePositive ht x).le).trans ?_
  have hu := hw.tupleTail ht x
  rw [show tupleWeight t x/16 = w/32+w/32 by unfold w; ring,exp_add] at hu
  linarith
end P23081
