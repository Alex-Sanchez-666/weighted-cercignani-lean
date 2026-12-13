import FlightRoute
open MeasureTheory Real Set Filter
namespace P23081
variable {d t : ℝ}

noncomputable def turnCloud (z : Cloud) : Cloud := ⟨z.1,z.2.1,-z.2.2⟩

theorem turnTwice (z : Cloud) : turnCloud (turnCloud z) = z := by simp [turnCloud]

theorem turnMeas : Measurable turnCloud := by
  apply cloudMeas
  intro N
  exact (sectorMeas N).comp (f := fun z : Sector N => (z.1,-z.2)) (by fun_prop)

noncomputable def rewind (d t : ℝ) (z : Cloud) := turnCloud (evolve d (turnCloud z) t)

theorem rewindMeas (d t : ℝ) : Measurable (rewind d t) :=
  turnMeas.comp ((evolveAt d t).comp turnMeas)

theorem rewindCode {N : ℕ} {x v : Fin N → R3} {l : FlightCode N}
    (hd : 0 < d) (h : ValidCode d t 0 x v l)
    (hy : (runCode d t 0 x v l).1 ∈ allowed d N) :
    rewind d t ⟨N,runCode d t 0 x v l⟩ = ⟨N,x,v⟩ := by
  have hb := h.route.reverse t
  rw [sub_self,sub_zero] at hb
  obtain ⟨m,hm,he⟩ := hb.encode hd
  have hh := (sectorChosen hd hy hm).trans he
  simp only [rewind,turnCloud,evolve,hh,neg_neg]

theorem evolveLeftInverse (hd : 0 < d) (ht : 0 ≤ t) :
    ∀ᵐ z ∂sectorVolume d, rewind d t (evolve d z t) = z := by
  rcases ht.eq_or_lt with he | hp
  · subst t
    exact Eventually.of_forall fun z => by simp [rewind,evolveZero,turnTwice]
  filter_upwards [regularSectorAE hd,interiorEndpoint hd t] with z hr he
  by_cases hz : z ∈ noOverlap d
  · obtain ⟨l,hl⟩ := regularCode hd hz hr hp
    have hc : evolve d z t = ⟨z.1,runCode d t 0 z.2.1 z.2.2 l⟩ :=
      congrArg (Sigma.mk z.1) (sectorChosen hd hz hl)
    rw [hc]
    exact rewindCode hd hl (he _ _ hl.path)
  rw [evolveOutside hz,rewind,evolveOutside (show turnCloud z ∉ noOverlap d from hz),turnTwice]
end P23081
