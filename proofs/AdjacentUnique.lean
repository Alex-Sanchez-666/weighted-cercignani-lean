import InternalRoute
open MeasureTheory Real Set
namespace P23081
variable {N : ℕ} {d s t T : ℝ} {x v y w z u : Fin N → R3} {c : Fin N → Bool}

theorem Route.endpointEq (h : Route d s x v t y w) (g : Route d s x v t z u) (hd : 0 < d) :
    y = z ∧ w = u := by
  obtain ⟨l,hl,he⟩ := h.encode hd
  obtain ⟨m,hm,hf⟩ := g.encode hd
  exact Prod.mk.inj (he.symm.trans ((hl.sameEnd hm hd).trans hf))

theorem InternalRoute.noEarlier (h : InternalRoute c d s x v T z u)
    (g : Route d s x v t y w) (hd : 0 < d) (hy : ¬ crossClear c d y) : T ≤ t := by
  by_contra! ht
  obtain ⟨p,q,hh,hc⟩ := h.prefix g.strictTime ht
  rw [(g.endpointEq hh hd).1] at hy
  exact hy hc

theorem InternalRoute.nextUnique (h : InternalRoute c d s x v t y w)
    (g : InternalRoute c d s x v T z u) (hd : 0 < d)
    (hy : ¬ crossClear c d y) (hz : ¬ crossClear c d z) :
    t = T ∧ y = z ∧ w = u := by
  have he := le_antisymm (h.noEarlier g.route hd hz) (g.noEarlier h.route hd hy)
  subst T
  exact ⟨rfl,h.route.endpointEq g.route hd⟩

theorem InternalRoute.prevUnique (h : InternalRoute c d t y w s x v)
    (g : InternalRoute c d T z u s x v) (hd : 0 < d)
    (hy : ¬ crossClear c d y) (hz : ¬ crossClear c d z) :
    t = T ∧ y = z ∧ w = u := by
  simpa using (h.reverse 0).nextUnique (g.reverse 0) hd hy hz
end P23081
