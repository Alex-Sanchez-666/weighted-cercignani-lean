import PickSplit
open MeasureTheory Real Set Filter
namespace P23081
variable {s n : ℕ} {E : Set (GasTuple s)}
noncomputable def pickCost (d : ℝ) (E : Set (GasTuple s)) (z : Cloud) :=
  ENNReal.ofReal ((d^2)^s) * ∑ i : Fin s ↪ Fin z.1,
    E.indicator (1 : GasTuple s → ENNReal) (picked i z.2)

theorem pickCostMeas (d : ℝ) (hE : MeasurableSet E) : Measurable (pickCost d E) := by
  apply cloudMeas
  intro n
  apply Measurable.const_mul
  change Measurable (fun x : Sector n => ∑ i : Fin s ↪ Fin n, E.indicator (1 : GasTuple s → ENNReal) (picked i x))
  apply Finset.measurable_fun_sum
  intro i _
  exact (measurable_const.indicator hE).comp (show Measurable (picked i) by unfold picked; fun_prop)

theorem orderedEvent (P : Measure Cloud) (d : ℝ) (hE : MeasurableSet E) :
    orderedMeasure P d s E = ∫⁻ z, pickCost d E z ∂P := by
  have h := orderedIntegral P d (show Measurable (E.indicator (1 : GasTuple s → ℝ)) from measurable_const.indicator hE)
    (fun x => indicator_nonneg (fun _ _ => zero_le_one) x : ∀ x, 0 ≤ E.indicator (1 : GasTuple s → ℝ) x)
  have hx (x : GasTuple s) : ENNReal.ofReal (E.indicator (1 : GasTuple s → ℝ) x) =
      E.indicator (1 : GasTuple s → ENNReal) x := by by_cases h : x ∈ E <;> simp [h]
  simp [hx,lintegral_indicator hE] at h
  rw [h]
  apply lintegral_congr
  intro z
  rw [pickCost,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_sum_of_nonneg
    (fun (i : Fin s ↪ Fin z.1) _ => show 0 ≤ E.indicator (1 : GasTuple s → ℝ) (picked i z.2) from indicator_nonneg (fun _ _ => zero_le_one) _)]
  simp_rw [hx]

theorem poissonPick {d : ℝ} (hd : 0 < d) (s n : ℕ) :
    poissonWeight (d^2)⁻¹ (n+s) * ENNReal.ofReal ((d^2)^s) *
      ((n+s).descFactorial s : ENNReal) = poissonWeight (d^2)⁻¹ n := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [← Nat.add_assoc,Nat.succ_descFactorial_succ,Nat.cast_mul,pow_succ (d^2) s,
      ENNReal.ofReal_mul (by positivity)]
    calc
      _ = ((↑(n+s+1:ℕ) : ENNReal)*poissonWeight (d^2)⁻¹ (n+s+1)) *
          ENNReal.ofReal (d^2) * ENNReal.ofReal ((d^2)^s) * ((n+s).descFactorial s : ENNReal) := by ac_rfl
      _ = _ := by
        rw [poissonSucc (by positivity),mul_right_comm (ENNReal.ofReal ((d^2)⁻¹)),← ENNReal.ofReal_mul (by positivity),
          inv_mul_cancel₀ (by positivity : d^2 ≠ 0),ENNReal.ofReal_one,one_mul,ih]
end P23081
