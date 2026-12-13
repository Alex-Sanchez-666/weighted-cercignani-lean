import RouteWeight
open MeasureTheory Real Set
namespace P23081
variable {N : ℕ} {x v y w z u a : Fin N → R3} {d s t : ℝ} {i j : Fin N} {n : R3}

theorem Route.strictTime (h : Route d s x v t y w) : s < t := by
  induction h with
  | leg hh => exact hh.1
  | join _ _ _ ih ig => exact ih.trans ig

theorem Route.peel (h : Route d s y w t z u) (hd : 0 < d) (hs : 0 < s)
    (g : Route d 0 x v t z u) : AfterCut d (t-s) y (-w) t x (-v) := by
  have hr := h.reverse t
  have hg := g.reverse t
  rw [sub_zero] at hg
  exact hr.cut hd (sub_lt_self _ hs) hg

theorem Route.interiorIff (h : Route d s y w t z u) (hd : 0 < d) (hs : 0 < s)
    (hy : y ∈ allowed d N) :
    Route d 0 x v s y w ↔ Route d 0 x v t z u := by
  refine ⟨fun g => g.glue hy h,fun g => ?_⟩
  have hh := ((h.peel hd hs g).interior hd hy).reverse t
  rwa [sub_self,sub_sub_cancel,neg_neg,neg_neg] at hh

theorem Route.hitIff (h : Route d s y w t z u) (hd : 0 < d) (hs : 0 < s)
    (hb : BinaryHit d y a w i j n) :
    Route d 0 x v s y a ↔ Route d 0 x v t z u := by
  refine ⟨fun g => .join g hb h,fun g => ?_⟩
  have hh := ((h.peel hd hs g).collision hd hb.reverse).reverse t
  rwa [sub_self,sub_sub_cancel,neg_neg,neg_neg] at hh

theorem Route.transportInterior (h : Route d s y w t z u) (hd : 0 < d) (hs : 0 ≤ s)
    (hy : y ∈ allowed d N) (f : GasField) :
    incomingWeight f d t ⟨N,z,u⟩ = incomingWeight f d s ⟨N,y,w⟩ := by
  rcases hs.eq_or_lt with h0|hp
  · subst s
    rw [h.incoming hd f]
    simp [incomingWeight]
  exact incomingEquiv hd hp (hp.trans h.strictTime) f (fun _ _ => h.interiorIff hd hp hy)

theorem Route.transportHit (h : Route d s y w t z u) (hd : 0 < d) (hs : 0 < s)
    (hb : BinaryHit d y a w i j n) (f : GasField) :
    incomingWeight f d t ⟨N,z,u⟩ = incomingWeight f d s ⟨N,y,a⟩ :=
  incomingEquiv hd hs (hs.trans h.strictTime) f (fun _ _ => h.hitIff hd hs hb)
end P23081
