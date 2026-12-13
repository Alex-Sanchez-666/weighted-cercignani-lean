import FlightSigned
open MeasureTheory Real Set
namespace P23081
variable {N : ℕ} {x v y w z u : Fin N → R3} {d s t T : ℝ}

def AfterCut (d t : ℝ) (y w : Fin N → R3) (T : ℝ) (z u : Fin N → R3) : Prop :=
  Route d t y w T z u ∨ ∃ a i j n, BinaryHit d y w a i j n ∧ Route d t y a T z u

theorem ClearLeg.tailRoute (h : ClearLeg d s T x v) (hs : s < t) (ht : t < T) :
    Route d t (drift x v (t-s)) v T (drift x v (T-s)) v := by
  have hh : ClearLeg d t T (drift x v (t-s)) v := by
    refine ⟨ht,fun r hr => ?_⟩
    rw [driftSum]
    exact h.2 _ ⟨by linarith [hr.1],by linarith [hr.2]⟩
  have he := Route.leg hh
  rw [driftSum,show t-s+(T-t) = T-s by ring] at he
  exact he

theorem ClearLeg.cutRoute (h : ClearLeg d s t x v) (hd : 0 < d)
    (ht : t < T) (g : Route d s x v T z u) :
    AfterCut d t (drift x v (t-s)) v T z u := by
  obtain ⟨l,hl,he⟩ := g.encode hd
  cases l with
  | nil =>
    rw [runCode,Prod.mk.injEq] at he
    obtain ⟨rfl,rfl⟩ := he
    exact .inl (ClearLeg.tailRoute hl h.1 ht)
  | cons p l =>
    have hb := hl.blocked hd t h
    rw [ValidCode] at hl
    rw [runCode] at he
    have hr := hl.2.2.route
    rw [he] at hr
    rcases hb.eq_or_lt with heq | hlt
    · subst t
      exact .inr ⟨_,_,_,_,hl.2.1,hr⟩
    exact .inl (.join (hl.1.tailRoute h.1 hlt) hl.2.1 hr)

theorem ValidCode.cutRoute {l : FlightCode N} (h : ValidCode d t s x v l) (hd : 0 < d)
    (ht : t < T) (g : Route d s x v T z u) :
    AfterCut d t (runCode d t s x v l).1 (runCode d t s x v l).2 T z u := by
  induction l generalizing s x v with
  | nil => exact ClearLeg.cutRoute h hd ht g
  | cons p l ih =>
    obtain ⟨m,hm,he⟩ := g.encode hd
    cases m with
    | nil =>
      have hb := h.blocked hd T hm
      rw [ValidCode] at h
      exact False.elim ((h.2.2.duration.trans ht).not_ge hb)
    | cons q m =>
      have htq := hm.blocked hd
      rw [ValidCode] at h hm
      have ht' := le_antisymm (htq _ h.1) ( hm.1.before h.1.1 (h.2.1.boundary hd))
      have hp : nextPos d s x v p = nextPos d s x v q := by unfold nextPos; rw [ht']
      have hh := h.2.1
      rw [hp] at hh
      have hv := hh.uniqueVelocity hm.2.1 hd
      rw [runCode] at he
      have hr := hm.2.2.route
      rw [he,← ht',← hp,← hv] at hr
      exact ih h.2.2 hr

theorem Route.cut (h : Route d s x v t y w) (hd : 0 < d) (ht : t < T)
    (g : Route d s x v T z u) : AfterCut d t y w T z u := by
  obtain ⟨l,hl,he⟩ := h.encode hd
  have hh := hl.cutRoute hd ht g
  rwa [he] at hh
end P23081
