import CloudObstacle
open MeasureTheory Real Set Filter
open scoped Classical
namespace P23081
variable {s : ℕ} {d t M : ℝ} {p q : TreeField}
variable {x : GasTuple s} {Y : ℝ → GasTuple s} {L : Set (GasTuple s)} {i : Fin s} {w : R3}
variable {h : R3 → ℝ} {T e A B : ℝ} {f : GasField}

variable {v n : R3} {r : ℝ}
variable {k : ℕ}

theorem obstacleJoin (hx : x ∈ permitted d s) (y : GasTuple k) :
    packSector (k+s) (tupleJoin (x,y)) ∈ noOverlap d ↔
      packSector k y ∈ noOverlap d ∧ packSector k y ∉ obstacleSet d x := by
  let e := tupleOrder s k
  have hl (i) : tupleJoin (x,y) (e (.inl i)) = x i :=
    congrFun (congrArg Prod.fst ((tupleSplit e).apply_symm_apply (x,y))) i
  have hr (i) : tupleJoin (x,y) (e (.inr i)) = y i :=
    congrFun (congrArg Prod.snd ((tupleSplit e).apply_symm_apply (x,y))) i
  constructor
  · intro ha
    refine ⟨joinHidden x y ha,?_⟩
    intro ho
    obtain ⟨i,hi⟩ := mem_iUnion.mp ho
    obtain ⟨j,hj⟩ := hi.2
    have hh : d < ‖(tupleJoin (x,y) (e (.inl i))).1 - (tupleJoin (x,y) (e (.inr j))).1‖ :=
      ha _ _ (e.injective.ne (by simp))
    rw [hl,hr] at hh
    exact hh.not_ge hj
  rintro ⟨hy,ho⟩
  have hb (i : Fin s) (j : Fin k) : d < ‖(x i).1 - (y j).1‖ := by
    by_contra! h
    exact ho (mem_iUnion.mpr ⟨i,hy,j,h⟩)
  intro i j hij
  change d < ‖(tupleJoin (x,y) i).1 - (tupleJoin (x,y) j).1‖
  obtain ⟨a,rfl⟩ := e.surjective i
  obtain ⟨b,rfl⟩ := e.surjective j
  cases a <;> cases b <;> simp only [hl,hr]
  · exact hx _ _ (fun h => hij (by rw [h]))
  · exact hb _ _
  · rw [norm_sub_rev]; exact hb _ _
  · exact hy _ _ (fun h => hij (by rw [h]))

theorem CloudWindow.obstacleSplit (hw : CloudWindow h T e A B f) (hx : x ∈ permitted d s)
    (y : GasTuple k) :
    joinWeight (startWeight f d) (x,y) = ENNReal.ofReal (tupleDensity f 0 x) *
      (obstacleSet d x)ᶜ.indicator (startWeight f d) (packSector k y) := by
  rw [joinWeight,hw.startProduct,joinGas,
    ENNReal.ofReal_mul (hw.tuplePositive (left_mem_Icc.mpr hw.time.pos.le) x).le,mul_assoc]
  by_cases ho : packSector k y ∈ obstacleSet d x
  · simp [indicator,obstacleJoin hx y,ho]
  rw [indicator_of_mem (mem_compl ho),hw.startProduct]
  simp [indicator,obstacleJoin hx y,ho]
end P23081
