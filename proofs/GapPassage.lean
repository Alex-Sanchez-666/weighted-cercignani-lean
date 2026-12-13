import GapClock
open MeasureTheory Real Set Filter
open scoped Classical
namespace P23081
variable {s : ℕ} {d t M : ℝ} {p q : TreeField}
variable {x : GasTuple s} {Y : ℝ → GasTuple s} {L : Set (GasTuple s)} {i : Fin s} {w : R3}
variable {h : R3 → ℝ} {T e A B : ℝ} {f : GasField}

variable {v n : R3} {r : ℝ}
variable {l c U E : ℝ} {y : GasTuple s}
variable {a b u : ℝ}
variable {η ρ R K D H : ℝ} {S : Set (R3 × R3)}
variable {N k : ℕ}

theorem ClearPast.closed (hc : ClearPast d η t x) (hd : 0 < d) (ht : 0 < t) :
    x ∈ closedTuple d s :=
  (Route.regular (hc.segment.route (show (0:ℝ) ∈ Ico 0 t from ⟨le_rfl,ht⟩))).closedEnd hd

theorem ClearPast.traceChildren (hc : ClearPast d η t x) (hd : 0 < d) (ht : 0 < t)
    (hx : x ∈ deepDomain d s t) :
    ∀ᵐ r ∂volume.restrict (Ioc 0 t), TraceChildren d r (freeTrack t x r) := by
  obtain ⟨Y,K,hy⟩ := deepTrackExists hd ht hx (hc.closed hd ht)
  filter_upwards [hy.children,(hc.segment.track hd ht hy).2] with r hr he
  rw [← he]
  exact hr

theorem GapScale.passage (g : GapScale d U l a η ρ R K N) (hw : CloudWindow h T e A B f)
    (hp : GasProfile h) (hb : ∀ v, perturb h e v ≤ l) (hU : U ≤ T)
    (hH : exp (-(a-a/2)*R^2) ≤ H) (ih : GapEstimate f d U a η H N k)
    (hs : s + (k+1) ≤ N) (ht : t ∈ Ioc 0 U) (hc : ClearPast d η t x)
    (hv : PositionGap (s*d) x y) (he : treeEnergy x ≤ R^2)
    (hx : x ∈ deepDomain d s t) :
    |∫ r in Ioc 0 t, ∑ i, gapRow f d r (freeTrack t x r) (freeTrack t y r) i| ≤
      (H/2 + R^2*spatialRadius*(4*K+treeRate*(N^2*(4*ρ/η))))*pairFlow a t x y := by
  have hm : MeasurableSet {r | freeTrack t x r ∉ permitted ρ s} :=
    (show Measurable (freeTrack t x) by unfold freeTrack back; fun_prop) (permittedMeas ρ s).compl
  have ht' : t ≤ 1 := by linarith [ht.2,hU,hw.time.small]
  refine clockPenalty hm (nearRestricted hc.separated g.speed g.sep.le t (by omega : s ≤ N))
    ⟨ht.1.le,ht'⟩ (treeEnergyNonneg x) (pairWeightPos a t x y).le he ((exp_pos _).le.trans hH) g.charge ?_
  filter_upwards [hc.traceChildren g.diam ht.1 hx,ae_restrict_mem measurableSet_Ioc] with r hr hu
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ =>
    g.row hw hp hb hU hH ih hs ⟨hu.1,hu.2.trans ht.2⟩ (hc.free ⟨hu.1.le,hu.2⟩)
      (hv.free t r) he hr i).trans_eq ?_)
  rw [← Finset.sum_mul,← Finset.sum_mul,pairFlowFree]
  by_cases hn : freeTrack t x r ∈ permitted ρ s
  · rw [if_pos hn,indicator_of_notMem (show r ∉ {b | freeTrack t x b ∉ permitted ρ s} from not_not.mpr hn)]
    rfl
  rw [if_neg hn,indicator_of_mem (show r ∈ {b | freeTrack t x b ∉ permitted ρ s} from hn)]
  rfl
end P23081
