import TraceChoice
open MeasureTheory Real Set Filter
open scoped Classical
namespace P23081
variable {s k : ℕ} {d t r : ℝ} {x : GasTuple s} {X : ℝ → GasTuple s} {L : Set (GasTuple s)}
    {w n : R3} {i : Fin s} {j : Fin (k+1)} {b : Bool}

variable {h : R3 → ℝ} {T e A B : ℝ} {f : GasField}

theorem SegmentedTrack.traceEq (hs : SegmentedTrack d t x X L) (hd : 0 < d) (ht : 0 < t) :
    traceBack d t x = X 0 ∧
    ∀ᵐ r ∂volume.restrict (Ioc 0 t), traceBack d (t-r) x = X r := by
  have hg := hs.prefixPath t ⟨ht,le_rfl⟩
  rw [hs.finish] at hg
  refine ⟨by simpa using traceBackRoute hd hg,?_⟩
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  filter_upwards [hs.balance.2.2,ae_restrict_mem measurableSet_Ioo] with r hr hu
  exact traceBackRoute hd ((Route.cut (hs.prefixPath r ⟨hu.1,hu.2.le⟩) hd hu.2 hg).interior hd hr)

noncomputable def traceStep (d : ℝ) (p q : TreeField) : TreeField := fun s t x =>
  if t = 0 then p s 0 x else if x ∈ closedTuple d s then
    p s 0 (traceBack d t x) + fluxAlong d t (fun r => traceBack d (t-r) x) q else 0

theorem CloudWindow.traceFixed (hw : CloudWindow h T e A B f) (hd : 0 < d)
    (ht : t ∈ Icc 0 treeWindow) (hx : x ∈ deepDomain d s t) :
    incomingSeries f d s t x =
      traceStep d (incomingSeries f d) (incomingSeries f d) s t x := by
  rcases ht.1.eq_or_lt with h0|h0
  · subst t; simp [traceStep]
  rw [traceStep,if_neg h0.ne']
  split
  next hc =>
    obtain ⟨Y,M,hy⟩ := deepTrackExists hd h0 hx hc
    obtain ⟨hz,ha⟩ := hy.segments.traceEq hd h0
    rw [hw.sumSectorBalance hd ht.2 hy.segments.balance (hy.segments.incoming hd h0 f)
      (hy.sectorLaw hd h0 ht.2 hw),hz]
    congr 1
    exact integral_congr_ae (ha.mono fun r hr => by simp only [hr])
  next hc => exact incomingOverlap hd f t hc
end P23081
