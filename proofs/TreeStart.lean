import TreeCeiling
open MeasureTheory Real Set Filter
namespace P23081
variable {s n : ℕ} {d t L : ℝ}

theorem joinGas (f : GasField) (x : GasTuple s) (y : GasTuple n) (t : ℝ) :
    tupleDensity f t (tupleJoin (x,y)) =
      tupleDensity f t x * tupleDensity f t y := by
  let a := tupleOrder s n
  have he : splitPick a (tupleJoin (x,y)) = (x,y) :=
    (tupleSplit a).apply_symm_apply (x,y)
  unfold tupleDensity
  rw [← Equiv.prod_comp a (fun i => gasSection f t (tupleJoin (x,y) i)),Fintype.prod_sum_type]
  have hx : (fun i => tupleJoin (x,y) (a (.inl i))) = x := congrArg Prod.fst he
  have hy : (fun i => tupleJoin (x,y) (a (.inr i))) = y := congrArg Prod.snd he
  apply congrArg₂ (· * ·)
  · exact Finset.prod_congr rfl fun i _ => congrArg (gasSection f t) (congrFun hx i)
  · exact Finset.prod_congr rfl fun i _ => congrArg (gasSection f t) (congrFun hy i)

variable {h : R3 → ℝ} {T e A B : ℝ} {f : GasField}

theorem CloudWindow.startProduct (hw : CloudWindow h T e A B f) (d : ℝ) (x : GasTuple s) :
    startWeight f d (packSector s x) =
    ENNReal.ofReal (tupleDensity f 0 x) *
      (noOverlap d).indicator (fun _ => (accept (d^2)⁻¹ d)⁻¹) (packSector s x) := by
  have hp : ∀ z, 0 < gasSection f 0 z := fun _ =>
    hw.mild.strictPos hw.time hw.small (left_mem_Icc.mpr hw.time.pos.le) _ _
  exact congrArg (fun r => ENNReal.ofReal r *
      (noOverlap d).indicator (fun _ => (accept (d^2)⁻¹ d)⁻¹) (packSector s x)) (expRatio hp x)

theorem joinHidden (x : GasTuple s) (y : GasTuple n)
    (h : packSector (n+s) (tupleJoin (x,y)) ∈ noOverlap d) :
    packSector n y ∈ noOverlap d := by
  let i : Fin n ↪ Fin (n+s) := ⟨fun j => tupleOrder s n (.inr j),
    fun _ _ he => Sum.inr.inj ((tupleOrder s n).injective he)⟩
  have he : tupleJoin (x,y) ∘ i = y :=
    congrArg Prod.snd ((tupleSplit (tupleOrder s n)).apply_symm_apply (x,y))
  have hh := separatedSub (z := tupleJoin (x,y)) (d := d) h i
  rw [he] at hh
  exact hh

theorem CloudWindow.startSplit (hw : CloudWindow h T e A B f) (d : ℝ)
    (x : GasTuple s) (y : GasTuple n) :
    joinWeight (startWeight f d) (x,y) ≤
    ENNReal.ofReal (tupleDensity f 0 x) * startWeight f d (packSector n y) := by
  rw [joinWeight,hw.startProduct,hw.startProduct,joinGas,
    ENNReal.ofReal_mul (hw.tuplePositive (left_mem_Icc.mpr hw.time.pos.le) x).le,mul_assoc]
  by_cases ha : packSector (n+s) (tupleJoin (x,y)) ∈ noOverlap d
  · rw [indicator_of_mem ha,indicator_of_mem (joinHidden x y ha)]
  simp [ha]
end P23081
