import RouteCut
open MeasureTheory Real Set
namespace P23081
variable {N : ℕ} {x v y w z u : Fin N → R3} {d s t T : ℝ}

theorem ClearLeg.glue (h : ClearLeg d s t x v) (hy : drift x v (t-s) ∈ allowed d N)
    (g : ClearLeg d t T (drift x v (t-s)) v) : ClearLeg d s T x v := by
  refine ⟨h.1.trans g.1,fun r hr => ?_⟩
  rcases lt_trichotomy r (t-s) with hlt|he|hgt
  · exact h.2 _ ⟨hr.1,hlt⟩
  · rwa [he]
  have hh := g.2 (r-(t-s)) ⟨by linarith,by linarith [hr.2]⟩
  rwa [driftSum,add_sub_cancel] at hh

theorem Route.prependLeg (g : Route d t y w T z u) (h : ClearLeg d s t x w)
    (he : y = drift x w (t-s)) (hy : y ∈ allowed d N) : Route d s x w T z u := by
  induction g generalizing s x with
  | @leg t T y w hg =>
    subst y
    rw [driftSum,show t-s+(T-t) = T-s by ring]
    exact .leg (h.glue hy hg)
  | join _ hb hc ih _ => exact .join (ih h he hy) hb hc

theorem Route.glue (h : Route d s x v t y w) (hy : y ∈ allowed d N)
    (g : Route d t y w T z u) : Route d s x v T z u := by
  induction h with
  | leg ha => exact g.prependLeg ha rfl hy
  | join ha hb _ _ ih => exact .join ha hb (ih hy g)

theorem Route.translate (h : Route d s x v t y w) (r : ℝ) :
    Route d (s+r) x v (t+r) y w := by
  induction h with
  | @leg s t x v ha =>
    have hh : ClearLeg d (s+r) (t+r) x v := by
      unfold ClearLeg
      rw [add_sub_add_right_eq_sub]
      exact ⟨add_lt_add_right ha.1 _,ha.2⟩
    simpa only [add_sub_add_right_eq_sub] using Route.leg hh
  | join _ hb _ ih ig => exact .join ih hb ig
end P23081
