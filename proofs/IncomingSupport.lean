import IncomingDomain
open MeasureTheory Real Set Filter
namespace P23081
variable {d t : ℝ} {s n : ℕ}

def closedTuple (d : ℝ) (s : ℕ) : Set (GasTuple s) :=
  {x | ClosedGas d (packSector s x).2.1}

theorem joinClosedSub (x : GasTuple s) (y : GasTuple n)
    (h : tupleJoin (x,y) ∈ closedTuple d (n+s)) : x ∈ closedTuple d s := by
  let i : Fin s ↪ Fin (n+s) := ⟨fun j => tupleOrder s n (.inl j),
    fun _ _ he => Sum.inl.inj ((tupleOrder s n).injective he)⟩
  have he : tupleJoin (x,y) ∘ i = x :=
    congrArg Prod.fst ((tupleSplit (tupleOrder s n)).apply_symm_apply (x,y))
  have hh : tupleJoin (x,y) ∘ i ∈ closedTuple d s :=
    fun j k hj => h (i j) (i k) (i.injective.ne hj)
  rwa [he] at hh

theorem incomingOverlap (hd : 0 < d) (f : GasField) (t : ℝ) {x : GasTuple s}
    (hx : x ∉ closedTuple d s) : incomingSeries f d s t x = 0 := by
  have hz (n : ℕ) (y : GasTuple n) : joinWeight (incomingWeight f d t) (x,y) = 0 := by
    let z := packSector (n+s) (tupleJoin (x,y))
    have hn : ¬ ClosedGas d z.2.1 := mt (joinClosedSub x y) hx
    have ho : z ∉ noOverlap d := fun ha => hn (fun i j hij => (ha i j hij).le)
    have he : ¬ ∃ l, backwardValid d (z.2,t) l := by
      rintro ⟨l,hl⟩
      exact hn (((ValidCode.path hl).reverse t).closedEnd hd)
    change incomingWeight f d t z = _
    simp [incomingWeight,he,startWeight,ho]
  simp [incomingSeries,factorialSeries,sliceMass,hz]

theorem attachOverlap (hd : 0 < d) (f : GasField) (t : ℝ) (x : GasTuple s)
    (i j : Fin s) (w n : R3) (hx : ‖(x i).1 - d • n - (x j).1‖ < d) :
    inFlux f d t x i w n = 0 := by
  have hn : attachParticle d x i w n ∉ closedTuple d (s+1) := by
    intro h
    have hh := h (0 : Fin (s+1)) j.succ (Fin.succ_ne_zero j).symm
    simp only [packSector,attachParticle,Fin.cons_zero,Fin.cons_succ] at hh
    exact hx.not_ge hh
  rw [inFlux,incomingOverlap hd f t hn,mul_zero]
end P23081
