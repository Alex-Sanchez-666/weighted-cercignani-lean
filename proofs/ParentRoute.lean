import MarkedHit
open MeasureTheory Real Set
namespace P23081
variable {N M : ℕ} {d s t : ℝ} {x v y w u : Fin N → R3} {c : Fin N → Bool}
  {i j : Fin N} {n : R3} {p : Fin M → Fin N}

theorem InternalRoute.restrictRoute (h : InternalRoute c d s x v t y w)
    (hp : Function.Injective p) (hc : ∀ i, c i = false ↔ ∃ a, p a = i) :
    Route d s (x ∘ p) (v ∘ p) t (y ∘ p) (w ∘ p) := by
  induction h with
  | @leg s t x v hh =>
    have hl : ClearLeg d s t (x ∘ p) (v ∘ p) :=
      ⟨hh.1,fun r hr a b hab => hh.2 r hr _ _ (hp.ne hab)⟩
    exact .leg hl
  | @join s t r x y z v w u a i j n h1 hb he h2 ih ig =>
    by_cases hi : c i = false
    · obtain ⟨l,hl⟩ := (hc i).mp hi
      obtain ⟨m,hm⟩ := (hc j).mp (he.symm.trans hi)
      exact .join ih (hb.restrict hp hl hm) ig
    have hv : u ∘ p = w ∘ p := by
      funext l
      exact hb.2.2.2.2.2.2.1 _ (fun e => hi ((hc i).mpr ⟨l,e⟩))
        (fun e => hi (he.trans ((hc j).mpr ⟨l,e⟩)))
    rw [hv] at ig
    have ha : y ∘ p ∈ allowed d M := by
      intro l m hne
      apply hb.2.2.2.2.2.2.2 (p l) (p m) (hp.ne hne)
      · exact fun h => hi ((hc i).mpr ⟨l,h.1⟩)
      exact fun h => hi ((hc i).mpr ⟨m,h.2⟩)
    exact ih.glue ha ig
variable {s k : ℕ}

theorem observedIff (s k : ℕ) (l : Fin (k+s)) :
    hiddenColor s k l = false ↔ ∃ a, obsIndex k a = l := by
  obtain ⟨i,rfl⟩ := (tupleOrder s k).surjective l
  cases i <;> simp [hiddenColor,obsIndex]

theorem observedInj (s k : ℕ) : Function.Injective (obsIndex k (s := s)) :=
  (tupleOrder s k).injective.comp Sum.inl_injective

theorem joinedObsPos (X : ℝ → GasTuple s) (r : ℝ) (p : GasTuple k) :
    phasePos (joinedLine X r p) ∘ obsIndex k = phasePos (X r) := by
  funext i
  simp [phasePos,joinedLine,obsIndex,tupleJoinLeft]

theorem joinedObsVel (X : ℝ → GasTuple s) (r : ℝ) (p : GasTuple k) :
    phaseVel (joinedLine X r p) ∘ obsIndex k = phaseVel (X r) := by
  funext i
  simp [phaseVel,joinedLine,obsIndex,tupleJoinLeft]

theorem realizeJoined {X : ℝ → GasTuple s} {r : ℝ} {z u : Fin (k+s) → R3}
    (ha : z ∘ obsIndex k = phasePos (X r)) (hb : u ∘ obsIndex k = phaseVel (X r)) :
    ∃ p : GasTuple k, phasePos (joinedLine X r p) = z ∧ phaseVel (joinedLine X r p) = u := by
  let y : GasTuple k := fun i => (z (hidIndex s i),u (hidIndex s i))
  refine ⟨toIntercept r y,?_⟩
  unfold joinedLine
  rw [impactCancel]
  constructor <;> funext i <;> obtain ⟨l,rfl⟩ := (tupleOrder s k).surjective i
  · cases l with
    | inl a => rw [phasePos,tupleJoinLeft]; exact (congrFun ha a).symm
    | inr a => rw [phasePos,tupleJoinRight]; rfl
  cases l with
  | inl a => rw [phaseVel,tupleJoinLeft]; exact (congrFun hb a).symm
  | inr a => rw [phaseVel,tupleJoinRight]; rfl
end P23081
