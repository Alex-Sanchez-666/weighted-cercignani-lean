import AdjacentPair
open MeasureTheory Real Set
namespace P23081
variable {N : ℕ} {d s t T : ℝ} {x v y w z u a : Fin N → R3} {c : Fin N → Bool}
    {i j : Fin N} {n : R3}

theorem Route.firstMixed (h : Route d s x v T z u) (c : Fin N → Bool) :
    InternalRoute c d s x v T z u ∨
    ∃ t y w a i j n, InternalRoute c d s x v t y w ∧ BinaryHit d y w a i j n ∧
      c i ≠ c j ∧ Route d t y a T z u := by
  induction h with
  | leg hh => exact .inl (.leg hh)
  | @join s t T x y z v w a u i j n h1 hb h2 ih ig =>
    rcases ih with ha|⟨r,p,b,l,m,k,q,hh,hg,he,hr⟩
    · by_cases he : c i = c j
      · rcases ig with hc|⟨r,p,b,l,m,k,q,hh,hg,hf,hr⟩
        · exact .inl (.join ha hb he hc)
        exact .inr ⟨_,_,_,_,_,_,_,.join ha hb he hh,hg,hf,hr⟩
      exact .inr ⟨_,_,_,_,_,_,_,ha,hb,he,h2⟩
    exact .inr ⟨_,_,_,_,_,_,_,hh,hg,he,.join hr hb h2⟩

theorem Route.lastMixed (h : Route d s x v T z u) (c : Fin N → Bool) :
    InternalRoute c d s x v T z u ∨
    ∃ t y w a i j n, Route d s x v t y w ∧ BinaryHit d y w a i j n ∧
      c i ≠ c j ∧ InternalRoute c d t y a T z u := by
  rcases (h.reverse 0).firstMixed c with ha|⟨r,p,b,l,m,k,q,hh,hg,he,hr⟩
  · exact .inl (by simpa using ha.reverse 0)
  exact .inr ⟨0-r,p,-l,-b,m,k,q,by simpa using hr.reverse 0,hg.reverse,he,
    by simpa using hh.reverse 0⟩

theorem BinaryHit.notCrossClear (h : BinaryHit d y w a i j n) (hd : 0 < d) (hc : c i ≠ c j) :
    ¬ crossClear c d y := fun he => (he i j hc).ne (h.distance hd).symm

theorem InternalRoute.excludesMixed (h : InternalRoute c d s x v T z u) (hd : 0 < d)
    (g : Route d s x v t y w) (hb : BinaryHit d y w a i j n) (hc : c i ≠ c j)
    (hr : Route d t y a T z u) : False :=
  hr.strictTime.not_ge (h.noEarlier g hd (hb.notCrossClear hd hc))
end P23081
