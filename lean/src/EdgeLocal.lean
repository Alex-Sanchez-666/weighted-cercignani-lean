import SphereReach
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {s : Set ℝ} {a : ℝ → ℝ≥0∞} {q c : ℝ≥0∞}

theorem edge_near (ha : Measurable a) (hs : MeasurableSet s) (hq : 0 < q) (hq' : q ≠ ⊤)
    (hl : ∀ θ ∈ s, q ≤ a θ) (hc : 0 < c) (hc' : c ≠ ⊤)
    {x y : Dir d} (hm : c ≤ surf d (capSet x s ∩ capSet y s))
    {Z : Dir d → ℝ} (hZ : Measurable Z) :
    inc Z (x,y) ≤ (q*c)⁻¹ * 2 * fee a Z x y := by
  let g := fun k σ : Dir d => a (arc (k,σ)) * inc Z (k,σ)
  have hg (k : Dir d) : Measurable (g k) :=
    (ha.comp (arc_left k).measurable).mul ((inc_meas hZ).comp (measurable_const.prodMk measurable_id))
  have h : q * inc Z (x,y) * surf d (capSet x s ∩ capSet y s) ≤
      ∫⁻ σ, 2 * (g x σ + g y σ) ∂surf d := by
    rw [← setLIntegral_const]
    refine le_trans (setLIntegral_mono' ((cap_meas x hs).inter (cap_meas y hs)) ?_)
      (setLIntegral_le_lintegral _ _)
    intro σ hσ
    refine (mul_le_mul_of_nonneg_left (inc_tri Z x σ y) (zero_le q)).trans ?_
    rw [mul_left_comm,mul_add,inc_swap Z σ y]
    exact mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_right (hl _ hσ.1) (zero_le _))
      (mul_le_mul_of_nonneg_right (hl _ hσ.2) (zero_le _))) (zero_le _)
  rw [lintegral_const_mul' _ _ (by finiteness),lintegral_add_left (hg x)] at h
  apply (ENNReal.mul_le_mul_left (ENNReal.mul_pos hq.ne' hc.ne').ne'
    (ENNReal.mul_ne_top hq' hc')).mp
  rw [← mul_assoc,← mul_assoc,ENNReal.mul_inv_cancel (ENNReal.mul_pos hq.ne' hc.ne').ne'
    (ENNReal.mul_ne_top hq' hc'),one_mul,mul_right_comm]
  exact ((mul_le_mul_of_nonneg_left hm (zero_le _)).trans h).trans
    (mul_le_mul_of_nonneg_left le_self_add (zero_le _))

theorem gap_patches (hd : 2 ≤ d) (ha : Measurable a) (hs : MeasurableSet s)
    (hq : 0 < q) (hq' : q ≠ ⊤) (hl : ∀ θ ∈ s, q ≤ a θ)
    (u : Dir d) (hu : 0 < arcMeasure u s) :
    GoodPatch a (univ : Set (Pair d)) := by
  obtain ⟨δ,hδ,c,hc,hc',hm⟩ := cap_overlap u hs hu
  apply whole_sphere hd
  intro x
  refine ⟨{p | dist p.1 p.2 < δ},?_,(q*c)⁻¹ * 2,
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (ENNReal.mul_pos hq.ne' hc.ne').ne') (by finiteness),?_⟩
  · exact (isOpen_lt (continuous_fst.dist continuous_snd) continuous_const).mem_nhds
      (show dist x x < δ by simpa)
  intro p hp Z hZ
  exact edge_near ha hs hq hq' hl hc hc' (hm _ _ hp) hZ

end P23081.V3

