import SectorScale
open MeasureTheory Set
namespace P23081
variable {s : ℕ}

theorem packCastEq {m : ℕ} (h : s=m) (z : GasTuple m) :
    packSector m z = packSector s (z ∘ Fin.cast h) := by
  subst m
  rfl

theorem packJoinZero (x : GasTuple s) (y : GasTuple 0) :
    packSector (0+s) (tupleJoin (x,y)) = packSector s x := by
  rw [packCastEq (Nat.zero_add s).symm]
  congr 1
  funext i
  have hi : tupleOrder s 0 (.inl i) = Fin.cast (Nat.zero_add s).symm i := by
    apply Fin.ext
    simp [tupleOrder]
  rw [Function.comp_apply,← hi]
  exact congrArg (fun z : GasTuple s × GasTuple 0 => z.1 i)
    ((tupleSplit (tupleOrder s 0)).apply_symm_apply (x,y))

theorem sliceZeroEq (w : Cloud → ENNReal) (x : GasTuple s) :
    sliceMass w 0 x = w (packSector s x) := by
  have hu : (volume : Measure (GasTuple 0)) univ = 1 := by
    change Measure.pi (fun _ : Fin 0 => (volume : Measure GasState)) univ = _
    rw [Measure.pi_univ]
    simp
  simp [sliceMass,joinWeight,packJoinZero,lintegral_const,hu]
end P23081
