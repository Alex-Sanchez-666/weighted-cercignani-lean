import HitUnique
open MeasureTheory Real Set Filter
namespace P23081
variable {N : ℕ} {x v : Fin N → R3} {d s t T : ℝ} {p q : Fin N × Fin N}
    {l m : FlightCode N}

theorem ClearLeg.before (h : ClearLeg d s T x v) (hs : s < t)
    (he : drift x v (t-s) ∉ allowed d N) : T ≤ t :=
  le_of_not_gt fun ht => he (h.2 _ ⟨sub_pos.mpr hs,sub_lt_sub_right ht s⟩)

theorem ValidCode.blocked (h : ValidCode d T s x v (p::l)) (hd : 0 < d) :
    ∀ t, ClearLeg d s t x v → t ≤ nextTime d s x v p := by
  rw [ValidCode] at h
  exact fun _ ht => ht.before h.1.1 (h.2.1.boundary hd)

theorem ValidCode.notFree (h : ValidCode d T s x v (p::l)) (hd : 0 < d) :
    ¬ ClearLeg d s T x v := by
  intro hf
  have ht := h.blocked hd T hf
  rw [ValidCode] at h
  exact h.2.2.duration.not_ge ht

theorem ValidCode.sameFirst (h : ValidCode d T s x v (p::l))
    (g : ValidCode d T s x v (q::m)) (hd : 0 < d) :
    nextTime d s x v p = nextTime d s x v q ∧ nextPos d s x v p = nextPos d s x v q ∧
    nextVel d s x v p = nextVel d s x v q := by
  have a := h.blocked hd
  have b := g.blocked hd
  rw [ValidCode] at h g
  have ht := le_antisymm (b _ h.1) (a _ g.1)
  have hx : nextPos d s x v p = nextPos d s x v q := by unfold nextPos; rw [ht]
  have hh := h.2.1
  rw [hx] at hh
  exact ⟨ht,hx,hh.uniqueVelocity g.2.1 hd⟩

theorem ValidCode.sameEnd (h : ValidCode d T s x v l) (g : ValidCode d T s x v m)
    (hd : 0 < d) : runCode d T s x v l = runCode d T s x v m := by
  induction l generalizing m s x v with
  | nil =>
    cases m with
    | nil => rfl
    | cons q m => exact False.elim (g.notFree hd h)
  | cons p l ih =>
    cases m with
    | nil => exact False.elim (h.notFree hd g)
    | cons q m =>
      obtain ⟨ht,hx,hv⟩ := h.sameFirst g hd
      rw [ValidCode] at h g
      have hh := h.2.2
      rw [ht,hx,hv] at hh
      rw [runCode,runCode,ht,hx,hv]
      exact ih hh g.2.2

theorem sectorChosen (hd : 0 < d) (hx : x ∈ allowed d N) (h : ValidCode d T 0 x v l) :
    sectorEvolve d N ((x,v),T) = runCode d T 0 x v l := by
  obtain ⟨k,⟨_,hk⟩,he⟩ := (sectorSpec d N).2.1 ((x,v),T) ⟨l,hx,h⟩
  exact he.trans (hk.sameEnd h hd)
end P23081
