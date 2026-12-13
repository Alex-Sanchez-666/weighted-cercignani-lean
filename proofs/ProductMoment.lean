import InitialTupleMoment
open MeasureTheory Real Set Filter
namespace P23081
variable {h : R3 → ℝ} {T e A B t : ℝ} {f : GasField}
theorem CloudWindow.tupleMomentEq (hw : CloudWindow h T e A B f) (hp : GasProfile h)
    (ht : t ∈ Icc 0 T) (s : ℕ) :
    (∫ x : GasTuple s, tupleWeight t x*tupleDensity f t x) =
    (s:ℝ) * ∫ z, gasWeight 0 z*gasSection f 0 z := by
  let g := fun (i j : Fin s) (z : GasState) =>
    (if i = j then gasWeight t z else 1)*gasSection f t z
  have hi (i j : Fin s) : Integrable (g i j) := by
    by_cases h : i = j
    · simpa [g,h] using hw.weightInt ht
    · simpa [g,h] using hw.sectionInt ht
  have he (i : Fin s) (x : GasTuple s) :
      gasWeight t (x i)*tupleDensity f t x = ∏ j, g i j (x j) := by
    simp only [g,Finset.prod_mul_distrib,tupleDensity,Finset.prod_ite_eq,Finset.mem_univ,if_true]
  have hv (i : Fin s) : (∫ x : GasTuple s, ∏ j, g i j (x j)) =
      ∫ z, gasWeight 0 z*gasSection f 0 z := by
    change (∫ x : GasTuple s, ∏ j, g i j (x j) ∂Measure.pi (fun _ => volume)) = _
    rw [integral_fintype_prod_eq_prod (g i)]
    have hf (j : Fin s) : (∫ z, g i j z) =
        if i = j then (∫ z, gasWeight 0 z*gasSection f 0 z) else 1 := by
      by_cases hh : i = j
      · simpa [g,hh] using hw.weightConservation ht
      · simpa [g,hh] using hw.unitMass hp ht
    simp [hf]
  simp_rw [tupleWeight,Finset.sum_mul,he]
  have hj (i : Fin s) : Integrable (fun x : GasTuple s => ∏ j, g i j (x j)) := Integrable.fintype_prod (f := g i) (hi i)
  rw [integral_finset_sum _ (fun i _ => hj i)]
  simp [hv]
end P23081
