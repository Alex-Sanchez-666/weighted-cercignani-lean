import EdgeLocal
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

def goodAngles (b : ℝ → ℝ) (ε : ℝ) := front ∩ (Ici ε ∩ b ⁻¹' Ici ε)

variable {b : ℝ → ℝ}

theorem good_meas (hb : Measurable b) (ε : ℝ) :
    MeasurableSet (goodAngles b ε) :=
  front_meas.inter (measurableSet_Ici.inter (hb measurableSet_Ici))

theorem Angular.band (h : Angular d b) (u : Dir d) :
    ∃ ε : ℝ, 0 < ε ∧ 0 < arcMeasure u (goodAngles b ε) := by
  by_contra! hn
  let t := fun n : ℕ => goodAngles b (1 / ((n:ℝ)+1))
  have hm : surf d (⋃ n,capSet u (t n)) = 0 := by
    apply measure_iUnion_null; intro n
    rw [cap_mass u u (good_meas h.meas _)]
    exact nonpos_iff_eq_zero.mp (hn _ (by positivity))
  have hz : (∫⁻ σ, draw b 1 (arc (u,σ)) ∂surf d) = 0 := by
    apply (lintegral_eq_zero_iff (draw_arc_meas h.meas _ _)).mpr
    filter_upwards [ae_iff.mpr (show surf d {σ | ¬ σ ∉ ⋃ n, capSet u (t n)} = 0 by simpa only [not_not, setOf_mem_eq] using hm)] with σ hσ
    dsimp only [draw,foldB,Pi.zero_apply]
    by_cases ho : arc (u,σ) ∈ front
    · rw [indicator_of_mem ho]
      have hb : b (arc (u,σ)) ≤ 0 := by
        by_contra! hp
        obtain ⟨n,hε⟩ := exists_nat_one_div_lt (lt_min ho.1 hp)
        exact hσ (mem_iUnion.mpr ⟨n,ho,(lt_min_iff.mp hε).1.le,(lt_min_iff.mp hε).2.le⟩)
      rw [ENNReal.ofReal_of_nonpos hb,mul_zero]
    · rw [indicator_of_notMem ho,mul_zero]
  rw [h.mass] at hz
  exact (h.mass_pos zero_lt_one).ne' hz

theorem exists_dir (hd : 2 ≤ d) : Nonempty (Dir d) := by
  cases d with
  | zero => omega
  | succ n => exact ⟨axis n⟩

theorem Angular.pointwise_gap (h : Angular d b) :
    GoodPatch (foldB b) (univ : Set (Pair d)) := by
  obtain ⟨u⟩ := exists_dir h.dim
  obtain ⟨ε,hε,hs⟩ := h.band u
  refine gap_patches h.dim (foldB_meas h.meas) (good_meas h.meas ε)
    (ENNReal.ofReal_pos.mpr hε) ENNReal.ofReal_ne_top ?_ u hs
  intro θ ht
  unfold foldB
  rw [indicator_of_mem ht.1]
  exact ENNReal.ofReal_le_ofReal ht.2.2

end P23081.V3

