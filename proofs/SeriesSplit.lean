import SeriesTail
open MeasureTheory Real Set Filter
namespace P23081
variable {s : ℕ} {w : Cloud → ENNReal}

noncomputable def finiteSeries (d : ℝ) (w : Cloud → ENNReal) (k : ℕ) (x : GasTuple s) :=
  ∑ n ∈ Finset.range k, poissonWeight (d^2)⁻¹ n * sliceMass w n x

theorem splitSeries (d : ℝ) (w : Cloud → ENNReal) (k : ℕ) (x : GasTuple s) :
    factorialSeries d w x = finiteSeries d w k x +
      factorialSeries d ((bigSector s k).indicator w) x := by
  let u := fun n => poissonWeight (d^2)⁻¹ n * sliceMass w n x
  have he : finiteSeries d w k x = ∑' n, if n < k then u n else 0 := by
    rw [tsum_eq_sum (s := Finset.range k) (fun n hn => if_neg (mt Finset.mem_range.mpr hn))]
    exact Finset.sum_congr rfl fun n hn => (if_pos (Finset.mem_range.mp hn)).symm
  rw [he,factorialSeries,factorialSeries,← ENNReal.tsum_add]
  apply tsum_congr
  intro n
  by_cases hn : n < k
  · have hz (y : GasTuple n) : joinWeight ((bigSector s k).indicator w) (x,y) = 0 :=
      indicator_of_notMem (show packSector (n+s) (tupleJoin (x,y)) ∉ bigSector s k from
        (show ¬s+k ≤ n+s by omega)) _
    rw [if_pos hn,show sliceMass ((bigSector s k).indicator w) n x = 0 by simp [sliceMass,hz],
      mul_zero,add_zero]
  have hz (y : GasTuple n) : joinWeight ((bigSector s k).indicator w) (x,y) = joinWeight w (x,y) :=
    indicator_of_mem (show packSector (n+s) (tupleJoin (x,y)) ∈ bigSector s k from
      (show s+k ≤ n+s by omega)) _
  simp only [if_neg hn,zero_add,sliceMass,hz]
end P23081
