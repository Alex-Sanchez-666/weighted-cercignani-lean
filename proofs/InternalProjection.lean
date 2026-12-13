import InternalCode
open MeasureTheory Real Set
namespace P23081
variable {N M : ℕ} {d s t : ℝ} {x v y w u : Fin N → R3} {c : Fin N → Bool}
  {i j : Fin N} {n : R3} {p : Fin M → Fin N}

theorem BinaryHit.restrict (h : BinaryHit d x v u i j n)
    (hp : Function.Injective p) {a b : Fin M} (ha : p a = i) (hb : p b = j) :
    BinaryHit d (x ∘ p) (v ∘ p) (u ∘ p) a b n := by
  subst i j
  obtain ⟨hne,hn,hx,hi,ha,hb,hc,hs⟩ := h
  refine ⟨fun e => hne (congrArg p e),hn,hx,hi,ha,hb,?_,?_⟩
  · exact fun l hl hk => hc _ (hp.ne hl) (hp.ne hk)
  exact fun l k hne h1 h2 => hs _ _ (hp.ne hne)
    (fun h => h1 ⟨hp h.1,hp h.2⟩) (fun h => h2 ⟨hp h.1,hp h.2⟩)

theorem InternalRoute.project (h : InternalRoute c d s x v t y w)
    (hp : Function.Injective p) (hc : ∀ i, c i = true ↔ ∃ a, p a = i) :
    RegularPath d s (x ∘ p) (v ∘ p) t (y ∘ p) (w ∘ p) := by
  induction h with
  | @leg s t x v hh =>
    have hl : ClearLeg d s t (x ∘ p) (v ∘ p) :=
      ⟨hh.1,fun r hr a b hab => hh.2 r hr _ _ (hp.ne hab)⟩
    exact hl.path
  | @join s t r x y z v w u a i j n h1 hb he h2 ih ig =>
    by_cases hi : c i = true
    · obtain ⟨l,hl⟩ := (hc i).mp hi
      obtain ⟨m,hm⟩ := (hc j).mp (he.symm.trans hi)
      exact .trans (.trans ih (.hit (hb.restrict hp hl hm))) ig
    have hv : u ∘ p = w ∘ p := by
      funext l
      exact hb.2.2.2.2.2.2.1 _ (fun e => hi ((hc i).mpr ⟨l,e⟩))
        (fun e => hi (he.trans ((hc j).mpr ⟨l,e⟩)))
    rw [hv] at ig
    exact .trans ih ig
end P23081
