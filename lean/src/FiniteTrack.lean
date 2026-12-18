import CleanFamily
open MeasureTheory Real Set Filter
namespace P23081
variable {N : ℕ} {d s t T : ℝ} {x v y w : Fin N → R3} {P : GasTuple N → Prop}

structure FiniteTrack (P : GasTuple N → Prop) (d s : ℝ) (x v : Fin N → R3)
    (t : ℝ) (y w : Fin N → R3) (u : ℝ → GasTuple N) : Prop where
  selected : SelectedTrack P d s x v t y w u
  finish : u t = zipPhase N (y,w)
  lines : ∃ L : Set (GasTuple N), L.Finite ∧ ∀ r ∈ Icc s t, toIntercept r (u r) ∈ L
  prefixPath : ∀ r ∈ Ioc s t, Route d s x v r (phasePos (u r)) (phaseVel (u r))

theorem ClearLeg.finiteTrack (h : ClearLeg d s t x v) (hs : 0 ≤ s)
    (hd : 0 < d) (ha : intercept (T-t) (drift x v (t-s)) (-v) ∉ lineBad d P) :
    ∃ u, FiniteTrack P d s x v t (drift x v (t-s)) v u := by
  let u := fun r : ℝ => zipPhase N (drift x v (r-s),v)
  refine ⟨u,⟨?_,rfl,?_,?_⟩⟩
  · refine ⟨(zipMeas N).comp (show Measurable (fun r : ℝ => (drift x v (r-s),v)) by
      unfold drift; fun_prop),?_,?_,?_⟩
    · have he : drift x v (s-s) = x := by funext i; simp [drift]
      simp only [u,he]
    · intro r hr
      have he : drift (drift x v (r-s)) v (t-r) = drift x v (t-s) := by
        rw [driftSum,show r-s+(t-r) = t-s by ring]
      rw [← he]
      exact ParticlePath.flight hr.2 _ _
    have hh := lineBadTransfer h.path hd T ha
    filter_upwards [ae_restrict_mem measurableSet_Ioo,ae_restrict_of_ae (lineGoodFlight hh)] with r hr hu
    exact ⟨h.2 (r-s) ⟨by linarith [hr.1],by linarith [hr.2]⟩,hu⟩
  · refine ⟨{intercept s x v},finite_singleton _,fun r _ => ?_⟩
    rw [mem_singleton_iff,← interceptDrift x v s r]
    funext i
    simp [u,toIntercept,zipPhase,travel,back,intercept]
  intro r hr
  exact Route.leg (show ClearLeg d s r x v from
    ⟨hr.1,fun b hb => h.2 b ⟨hb.1,hb.2.trans_le (by linarith [hr.2])⟩⟩)
end P23081
