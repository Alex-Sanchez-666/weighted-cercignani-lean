import CodeUnique
open MeasureTheory Real Set Filter
namespace P23081
variable {N : ℕ}

inductive Route (d : ℝ) : ℝ → (Fin N → R3) → (Fin N → R3) →
    ℝ → (Fin N → R3) → (Fin N → R3) → Prop
  | leg {s t x v} (h : ClearLeg d s t x v) : Route d s x v t (drift x v (t-s)) v
  | join {s t r x y z v w u a i j n} :
      Route d s x v t y w → BinaryHit d y w u i j n → Route d t y u r z a →
      Route d s x v r z a

variable {x y z v w u a : Fin N → R3} {d s t r T : ℝ} {l : FlightCode N}
    {i j : Fin N} {n : R3}

theorem Route.reverse (h : Route d s x v t y w) (T : ℝ) :
    Route d (T-t) y (-w) (T-s) x (-v) := by
  induction h with
  | @leg s t x v hc =>
    have hr : T-s-(T-t) = t-s := by ring
    have hb : ClearLeg d (T-t) (T-s) (drift x v (t-s)) (-v) := by
      refine ⟨by linarith [hc.1],fun b hb => ?_⟩
      rw [driftBack]
      exact hc.2 _ ⟨by linarith [hb.2],by linarith [hb.1]⟩
    have he := Route.leg hb
    rw [hr,driftBack,sub_self,show drift x v 0 = x by funext k; simp [drift]] at he
    exact he
  | join _ hb _ ha hc => exact .join hc hb.reverse ha

theorem ValidCode.route (h : ValidCode d T s x v l) :
    Route d s x v T (runCode d T s x v l).1 (runCode d T s x v l).2 := by
  induction l generalizing s x v with
  | nil => exact .leg h
  | cons p l ih =>
    rw [ValidCode] at h
    exact .join (.leg h.1) h.2.1 (ih h.2.2)

def Encoded (d s : ℝ) (x v : Fin N → R3) (t : ℝ) (y w : Fin N → R3) :=
  ∃ l, ValidCode d t s x v l ∧ runCode d t s x v l = (y,w)

theorem Encoded.join (h : Encoded d s x v t y w) (hb : BinaryHit d y w u i j n)
    (g : Encoded d t y u r z a) (hd : 0 < d) : Encoded d s x v r z a := by
  obtain ⟨l,hl,he⟩ := h
  induction l generalizing s x v with
  | nil =>
    rw [runCode,Prod.mk.injEq] at he
    obtain ⟨rfl,rfl⟩ := he
    obtain ⟨m,hm,hg⟩ := g
    obtain ⟨ht,hx,hn,hw⟩ := hb.predict hd
    refine ⟨(i,j)::m,?_,?_⟩
    · rw [ValidCode,ht,hx,hw,hn]; exact ⟨hl,hb,hm⟩
    rw [runCode,ht,hx,hw]; exact hg
  | cons p l ih =>
    rw [ValidCode] at hl
    rw [runCode] at he
    obtain ⟨m,hm,hg⟩ := ih hl.2.2 he
    exact ⟨p::m,by rw [ValidCode]; exact ⟨hl.1,hl.2.1,hm⟩,hg⟩

theorem Route.encode (h : Route d s x v t y w) (hd : 0 < d) : Encoded d s x v t y w := by
  induction h with
  | leg hc => exact ⟨[],hc,rfl⟩
  | join _ hb _ ha hc => exact ha.join hb hc hd
end P23081
