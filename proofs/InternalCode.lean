import AdjacentUnique
open MeasureTheory Real Set
namespace P23081
variable {N : ℕ} {d s t r : ℝ} {x v y w z u a : Fin N → R3} {c : Fin N → Bool}
  {i j : Fin N} {n : R3}

def InternalCode (c : Fin N → Bool) (d s : ℝ) (x v : Fin N → R3) (t : ℝ) (y w : Fin N → R3) :=
  ∃ l : FlightCode N, (∀ p ∈ l, c p.1 = c p.2) ∧ ValidCode d t s x v l ∧
    runCode d t s x v l = (y,w)

theorem InternalCode.join (h : InternalCode c d s x v t y w) (hb : BinaryHit d y w u i j n)
    (hc : c i = c j) (g : InternalCode c d t y u r z a) (hd : 0 < d) :
    InternalCode c d s x v r z a := by
  obtain ⟨l,hs,hl,he⟩ := h
  induction l generalizing s x v with
  | nil =>
    rw [runCode,Prod.mk.injEq] at he
    obtain ⟨rfl,rfl⟩ := he
    obtain ⟨m,hk,hm,hg⟩ := g
    obtain ⟨ht,hx,hn,hw⟩ := hb.predict hd
    refine ⟨(i,j)::m,List.forall_mem_cons.mpr ⟨hc,hk⟩,?_,?_⟩
    · rw [ValidCode,ht,hx,hw,hn]; exact ⟨hl,hb,hm⟩
    rw [runCode,ht,hx,hw]; exact hg
  | cons p l ih =>
    rw [ValidCode] at hl
    rw [runCode] at he
    simp only [List.forall_mem_cons] at hs
    obtain ⟨m,hk,hm,hg⟩ := ih hs.2 hl.2.2 he
    exact ⟨p::m,List.forall_mem_cons.mpr ⟨hs.1,hk⟩,by rw [ValidCode]; exact ⟨hl.1,hl.2.1,hm⟩,hg⟩

theorem internalCodeIff (hd : 0 < d) :
    InternalRoute c d s x v t y w ↔ InternalCode c d s x v t y w := by
  constructor
  · intro h
    induction h with
    | leg hh => exact ⟨[],by simp,hh,rfl⟩
    | join _ hb hc _ ih ig => exact ih.join hb hc ig hd
  rintro ⟨l,hs,hl,he⟩
  induction l generalizing s x v with
  | nil =>
    rw [runCode,Prod.mk.injEq] at he
    obtain ⟨rfl,rfl⟩ := he
    exact .leg hl
  | cons p l ih =>
    rw [ValidCode] at hl
    simp only [List.forall_mem_cons] at hs
    exact .join (.leg hl.1) hl.2.1 hs.1 (ih hs.2 hl.2.2 he)

theorem internalMeas {α : Type} [MeasurableSpace α] (c : Fin N → Bool) (hd : 0 < d)
    {S T : α → ℝ} {X V Y W : α → Fin N → R3}
    (hs : Measurable S) (ht : Measurable T) (hx : Measurable X) (hv : Measurable V)
    (hy : Measurable Y) (hw : Measurable W) :
    Measurable (fun p => InternalRoute c d (S p) (X p) (V p) (T p) (Y p) (W p)) := by
  simp only [internalCodeIff hd,InternalCode]
  apply Measurable.exists
  intro l
  obtain ⟨ha,hb⟩ := codeMeas d ht hs hx hv l
  exact measurable_const.and (ha.and (measurableSet_setOf.mp
    (measurableSet_eq_fun hb (hy.prodMk hw))))
end P23081
