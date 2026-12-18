import RouteBranch
open MeasureTheory Real Set
namespace P23081
variable {N : ℕ} {x v y w z u : Fin N → R3} {d s t T : ℝ}

theorem Route.incoming (h : Route d 0 x v t y w) (hd : 0 < d) (f : GasField) :
    incomingWeight f d t ⟨N,y,w⟩ = startWeight f d ⟨N,x,v⟩ := by
  have hr := h.reverse t
  rw [sub_self,sub_zero] at hr
  obtain ⟨l,hl,he⟩ := hr.encode hd
  rw [incomingCode hd f (z := ⟨N,y,w⟩) (l := l) hl]
  change startWeight f d (turnCloud ⟨N,runCode d t 0 y (-w) l⟩) = _
  rw [he]
  change startWeight f d ⟨N,x,- -v⟩ = _
  rw [neg_neg]

theorem incomingNoRoute (f : GasField) (ht : 0 < t)
    (hn : ¬ ∃ x v, Route d 0 x v t y w) :
    incomingWeight f d t ⟨N,y,w⟩ = 0 := by
  have hh : ¬ ∃ l, backwardValid d ((y,w),t) l := by
    rintro ⟨l,hl⟩
    change ValidCode d t 0 y (-w) l at hl
    have hr := hl.route.reverse t
    rw [sub_self,sub_zero,neg_neg] at hr
    exact hn ⟨_,_,hr⟩
  simp only [incomingWeight,if_neg ht.ne',dif_neg hh]

theorem incomingEquiv (hd : 0 < d) (hs : 0 < s) (ht : 0 < t) (f : GasField)
    (he : ∀ x v, Route d 0 x v s y w ↔ Route d 0 x v t z u) :
    incomingWeight f d t ⟨N,z,u⟩ = incomingWeight f d s ⟨N,y,w⟩ := by
  by_cases hh : ∃ x v, Route d 0 x v s y w
  · obtain ⟨x,v,h⟩ := hh
    rw [((he x v).mp h).incoming hd f,h.incoming hd f]
  rw [incomingNoRoute f hs hh,incomingNoRoute f ht]
  rintro ⟨x,v,h⟩
  exact hh ⟨x,v,(he x v).mpr h⟩
end P23081
