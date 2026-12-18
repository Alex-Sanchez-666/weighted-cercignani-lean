import Accumulation
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

def capSet (k : Dir d) (s : Set ℝ) := {σ : Dir d | arc (k,σ) ∈ s}
def arcMeasure (k : Dir d) := (surf d).map (fun σ => arc (k,σ))
instance arcMeasure_finite (k : Dir d) : IsFiniteMeasure (arcMeasure k) := by
  unfold arcMeasure; infer_instance
@[fun_prop] lemma arc_left (k : Dir d) : Continuous (fun σ => arc (k,σ)) :=
  arc_cont.comp (continuous_const.prodMk continuous_id)

lemma cap_meas (k : Dir d) {s : Set ℝ} (hs : MeasurableSet s) : MeasurableSet (capSet k s) :=
  (arc_left k).measurable hs

lemma cap_mass (u k : Dir d) {s : Set ℝ} (hs : MeasurableSet s) :
    surf d (capSet k s) = arcMeasure u s := by
  have h := arc_congr k u (f:=s.indicator (fun _ => 1)) (measurable_const.indicator hs)
  unfold arcMeasure
  rw [Measure.map_apply (arc_left u).measurable hs]
  have hi (x : Dir d) :
      (∫⁻ σ, s.indicator (fun _ => 1) (arc (x,σ)) ∂surf d) = surf d (capSet x s) := by
    change (∫⁻ σ, (capSet x s).indicator (fun _ => 1) σ ∂surf d) = _
    rw [lintegral_indicator (cap_meas x hs),setLIntegral_one]
  rw [hi k,hi u] at h
  exact h

theorem cap_overlap (u : Dir d) {s : Set ℝ} (hs : MeasurableSet s) (hm : 0 < arcMeasure u s) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ c : ℝ≥0∞, 0 < c ∧ c ≠ ⊤ ∧ ∀ k l : Dir d, dist k l < δ →
      c ≤ surf d (capSet k s ∩ capSet l s) := by
  let μ := arcMeasure u
  obtain ⟨K,hKs,hK,hp⟩ := hs.exists_lt_isCompact_of_ne_top (measure_ne_top μ _) hm
  obtain ⟨U,hKU,hU,hq⟩ := K.exists_isOpen_lt_add (measure_ne_top μ _) hp.ne'
  obtain ⟨ε,he,hi⟩ := hK.exists_cthickening_subset_open hU hKU
  obtain ⟨δ,hd,hδ⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous (arc_cont (d:=d))) ε he
  refine ⟨δ,hd,μ K + μ K - μ U,tsub_pos_iff_lt.mpr hq, ?_,?_⟩
  · exact ne_of_lt (lt_of_le_of_lt tsub_le_self (by finiteness))
  intro k l hkl
  have hin : capSet k K ∪ capSet l K ⊆ capSet k U := by
    rintro σ (hx|hx)
    · exact hKU hx
    · have h : dist (k,σ) (l,σ) < δ := by simpa [Prod.dist_eq] using hkl
      exact hi (Metric.mem_cthickening_of_dist_le _ _ ε K hx (hδ h).le)
  apply le_trans _ (measure_mono (inter_subset_inter (show capSet k K ⊆ capSet k s from
    fun _ h => hKs h) (show capSet l K ⊆ capSet l s from fun _ h => hKs h)))
  apply tsub_le_iff_right.mpr
  rw [← cap_mass u k hK.measurableSet, ← cap_mass u k hU.measurableSet]
  have hz := measure_union_add_inter (μ:=surf d) (capSet k K) (cap_meas l hK.measurableSet)
  rw [cap_mass u l hK.measurableSet, ← cap_mass u k hK.measurableSet] at hz
  rw [← hz, add_comm _ (surf d (capSet k U))]
  exact add_le_add (measure_mono hin) le_rfl

end P23081.V3

