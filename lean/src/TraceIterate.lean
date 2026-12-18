import TraceTime
open MeasureTheory Real Set Filter
open scoped Classical
namespace P23081
variable {s : ℕ} {d t M : ℝ} {p q : TreeField}
variable {x : GasTuple s} {Y : ℝ → GasTuple s} {L : Set (GasTuple s)} {i : Fin s} {w : R3}
variable {h : R3 → ℝ} {T e A B : ℝ} {f : GasField}

theorem CloudWindow.traceBound (hw : CloudWindow h T e A B f) (hp : GasProfile h)
    (hd : 0 < d) : TraceBound d 1 (incomingSeries f d) :=
  ⟨hw.incomingJoint hd,zero_le_one,(hw.deepTree hp hd le_rfl).uniform
    (zero_le_one.trans treeRadiusOne) (le_add_of_nonneg_left zero_le_one) (treeWindowSmall le_rfl)
    (by unfold envelopeFactor; positivity : 0 ≤ envelopeFactor d (3/2))
    (hw.incomingBound hd (deepDomain d) treeWindow)⟩

theorem CloudWindow.traceContract (hw : CloudWindow h T e A B f) (hp : GasProfile h)
    (hd : 0 < d) (hq : TreeMeas q) (he : TraceBound d M (incomingSeries f d-q)) :
    TraceBound d (M/2) (incomingSeries f d-traceStep d (incomingSeries f d) q) := by
  have hb := hw.traceBound hp hd
  have hm := div_nonneg he.pos (by norm_num : (0:ℝ) ≤ 2)
  refine ⟨fun s => (hb.meas s).sub (hb.meas.step hq d s),hm,?_⟩
  intro s t ht x hx
  have hn := mul_nonneg hm (treeCapNonneg (zero_le_one.trans treeRadiusOne) treeSlope t (treeEnergy x) s)
  simp only [Pi.sub_apply]
  rw [hw.traceFixed hd ht hx]
  rcases ht.1.eq_or_lt with h0|h0
  · subst t; simpa [traceStep] using hn
  by_cases hc : x ∈ closedTuple d s
  · obtain ⟨Y,L,hy⟩ := deepTrackExists hd h0 hx hc
    have hh (a : TreeField) : fluxAlong d t (fun r => traceBack d (t-r) x) a = fluxAlong d t Y a :=
      integral_congr_ae ((hy.segments.traceEq hd h0).2.mono fun r hr => by simp only [hr])
    simp only [traceStep,if_neg h0.ne',if_pos hc,add_sub_add_left_eq_sub,hh]
    rw [hb.fluxSub he ht.2 hy]
    exact (he.time ht.2 hy).2
  simpa [traceStep,h0.ne',hc] using hn

noncomputable def traceIterate (d : ℝ) (p : TreeField) : ℕ → TreeField
  | 0 => 0
  | n+1 => traceStep d p (traceIterate d p n)

theorem TreeMeas.iterate (hp : TreeMeas p) (d : ℝ) (n : ℕ) : TreeMeas (traceIterate d p n) := by
  induction n with
  | zero => exact fun _ => measurable_const
  | succ n ih => exact hp.step ih d

theorem CloudWindow.traceRemainder (hw : CloudWindow h T e A B f) (hp : GasProfile h)
    (hd : 0 < d) (n : ℕ) :
    TraceBound d ((1/2:ℝ)^n) (incomingSeries f d - traceIterate d (incomingSeries f d) n) := by
  induction n with
  | zero => simpa [traceIterate] using hw.traceBound hp hd
  | succ n ih =>
    rw [pow_succ,mul_one_div,traceIterate]
    exact hw.traceContract hp hd ((hw.traceBound hp hd).meas.iterate d n) ih
end P23081
