import SeriesCost
import PickError
open MeasureTheory Real Set Filter
namespace P23081
variable {s n : ℕ} {d t : ℝ} {f : GasField}

theorem rewindOutside {z : Cloud} (hz : z ∉ noOverlap d) (t : ℝ) :
    rewind d t z = z := by
  rw [rewind,evolveOutside (show turnCloud z ∉ noOverlap d from hz),turnTwice]

theorem joinPermitted (x : GasTuple s) (y : GasTuple n)
    (h : packSector (n+s) (tupleJoin (x,y)) ∈ noOverlap d) : x ∈ permitted d s := by
  let i : Fin s ↪ Fin (n+s) := ⟨fun j => tupleOrder s n (.inl j),
    fun _ _ he => Sum.inl.inj ((tupleOrder s n).injective he)⟩
  have he : tupleJoin (x,y) ∘ i = x :=
    congrArg Prod.fst ((tupleSplit (tupleOrder s n)).apply_symm_apply (x,y))
  exact he ▸ (separatedSub (z := tupleJoin (x,y)) (d := d) h i)

theorem physicalOutside {x : GasTuple s} (hx : x ∉ permitted d s) (f : GasField) (t : ℝ) :
    physicalSeries f d t x = 0 := by
  have he (n : ℕ) (y : GasTuple n) : joinWeight (startWeight f d ∘ rewind d t) (x,y) = 0 := by
    have hn := mt (joinPermitted (d := d) x y) hx
    rw [joinWeight,Function.comp_apply,rewindOutside hn,startWeight,Pi.mul_apply,
      indicator_of_notMem hn,mul_zero]
  simp [physicalSeries,factorialSeries,sliceMass,he]
end P23081
