import TraceDepth
open MeasureTheory Real Set Filter
open scoped Classical
namespace P23081
variable {s : ℕ} {d t M : ℝ} {p q : TreeField}
variable {x : GasTuple s} {Y : ℝ → GasTuple s} {L : Set (GasTuple s)} {i : Fin s} {w : R3}
variable {h : R3 → ℝ} {T e A B : ℝ} {f : GasField}

noncomputable def rootMajor (t : ℝ) (z : GasState) := (1+gasRadius) * gasMajor t z
noncomputable def rootBase := 1+(1+gasRadius)*majorMass
noncomputable def rootTuple (t : ℝ) (x : GasTuple s) := ∏ i, rootMajor t (x i)

theorem rootBaseOne : 1 ≤ rootBase :=
  le_add_of_nonneg_right (mul_nonneg (add_nonneg zero_le_one gasRadiusPos.le) majorMassNonneg)

theorem rootMajorNonneg (t : ℝ) (z : GasState) : 0 ≤ rootMajor t z :=
  mul_nonneg (add_nonneg zero_le_one gasRadiusPos.le)
    (mul_nonneg (sq_nonneg _) (exp_pos _).le)

theorem CloudWindow.rootPoint (hw : CloudWindow h T e A B f) (ht : t ∈ Icc 0 T)
    (z : GasState) : gasSection f t z ≤ rootMajor t z ^ 2 := by
  let Y := cloudY t z.1 z.2
  have hy : 0 ≤ Y := cloudYNonneg _ _ _
  have hf : gasSection f t z ≤ gasRadius*exp (-decay t*Y) :=
    (le_abs_self _).trans (hw.mild.control.bound t ht z.1 z.2)
  change _ ≤ ((1+gasRadius)*(speed z.2^2 * exp (-(1/8)*Y)))^2
  rw [mul_pow,mul_pow,← mul_assoc, sq (exp _),← exp_add]
  apply hf.trans
  apply mul_le_mul _ _ (exp_pos _).le (by positivity)
  · have ha : 1 ≤ (speed z.2 ^ 2)^2 := one_le_pow₀ (one_le_pow₀ (speed_one _))
    exact le_trans (by nlinarith : gasRadius ≤ (1+gasRadius)^2)
      (le_mul_of_one_le_right (sq_nonneg _) ha)
  apply exp_le_exp.mpr
  nlinarith [mul_le_mul_of_nonneg_right (decayLower (ht.2.trans hw.time.small)) hy]

theorem CloudWindow.rootProduct (hw : CloudWindow h T e A B f) (ht : t ∈ Icc 0 T)
    (x : GasTuple s) : tupleDensity f t x ≤ rootTuple t x ^ 2 := by
  unfold rootTuple
  rw [← Finset.prod_pow]
  exact Finset.prod_le_prod (fun i _ => hw.mild.nonneg t ht _ _) (fun i _ => hw.rootPoint ht (x i))

theorem rootTupleInt (s : ℕ) (t : ℝ) :
    Integrable (rootTuple t : GasTuple s → ℝ) ∧ (∫ x : GasTuple s, rootTuple t x) ≤ rootBase^s := by
  have hi : Integrable (rootMajor t) := (gasMajorIntegral t).1.const_mul (1+gasRadius)
  refine ⟨Integrable.fintype_prod (f := fun _ : Fin s => rootMajor t) (fun _ => hi),?_⟩
  change (∫ x : GasTuple s, ∏ i, rootMajor t (x i) ∂Measure.pi (fun _ => volume)) ≤ _
  rw [integral_fintype_prod_eq_pow (rootMajor t),Fintype.card_fin]
  apply pow_le_pow_left₀ (integral_nonneg (rootMajorNonneg t))
  unfold rootMajor rootBase
  rw [integral_const_mul,(gasMajorIntegral t).2]
  exact le_add_of_nonneg_left zero_le_one
end P23081
