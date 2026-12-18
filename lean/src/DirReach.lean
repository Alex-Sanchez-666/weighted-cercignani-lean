import Accumulation
import Mathlib.Analysis.NormedSpace.Connected
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

open Metric
variable {X : Type*} [TopologicalSpace X]

theorem reach_all [PreconnectedSpace X] {R : X → X → Prop}
    (hr : ∀ x, ∀ᶠ y in 𝓝 x, R x y)
    (hl : ∀ x, ∀ᶠ y in 𝓝 x, R y x)
    (ht : ∀ x y z, R x y → R y z → R x z) (x y : X) : R x y := by
  have ho : IsOpen {z | R x z} := isOpen_iff_mem_nhds.mpr fun z hz =>
    (hr z).mono fun t h => ht x z t hz h
  have hc : IsClosed {z | R x z} := isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr fun z hz =>
    (hl z).mono fun t h hxt => hz (ht x t z hxt h))
  have hu := IsClopen.eq_univ ⟨hc,ho⟩ ⟨x,(hr x).self_of_nhds⟩
  exact show y ∈ {z | R x z} by rw [hu]; exact mem_univ _

theorem surf_positive (d : ℕ) [NeZero d] : (surf d).IsOpenPosMeasure := by
  constructor
  rintro U ho ⟨k,hk⟩ hzero
  apply surf_mass (d:=d)
  refine isCompact_univ.induction_on (p:=fun s => surf d s = 0) (measure_empty)
    (fun _ _ hs ht => measure_mono_null hs ht) (fun _ _ => measure_union_null) ?_
  intro x _
  obtain ⟨Q,hQ⟩ := choose_turn x k
  have hx : turn Q x = k := Subtype.ext hQ
  refine ⟨turn Q ⁻¹' U,mem_nhdsWithin_of_mem_nhds
    ((ho.preimage (continuous_turn Q)).mem_nhds (show turn Q x ∈ U by rwa [hx])), ?_⟩
  exact ((turn_preserves Q).measure_preimage ho.measurableSet.nullMeasurableSet).trans hzero

theorem dir_preconnected (hd : 2 ≤ d) : PreconnectedSpace (Dir d) := by
  have h : 1 < Module.finrank ℝ (Vel d) := by simpa [Vel] using hd
  exact isPreconnected_iff_preconnectedSpace.mp
    (isPreconnected_sphere (Module.one_lt_rank_of_one_lt_finrank h) (0:Vel d) 1)

end P23081.V3

