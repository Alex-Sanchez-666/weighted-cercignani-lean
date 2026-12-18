import PatchEnergy
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {a : ℝ → ℝ≥0∞} {s : Set (Pair d)}

def GoodPatch (a : ℝ → ℝ≥0∞) (s : Set (Pair d)) :=
  ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ p ∈ s, ∀ Z : Dir d → ℝ, Measurable Z →
    inc Z p ≤ C * fee a Z p.1 p.2

def ConnectedBy (a : ℝ → ℝ≥0∞) (x y : Dir d) :=
  ∃ s ∈ 𝓝 (x,y), GoodPatch a s

lemma GoodPatch.mono {t : Set (Pair d)} (h : GoodPatch a s) (ht : t ⊆ s) :
    GoodPatch a t := by
  obtain ⟨C,hC,h⟩ := h
  exact ⟨C,hC,fun p hp => h p (ht hp)⟩

lemma GoodPatch.union {t : Set (Pair d)} (hs : GoodPatch a s) (ht : GoodPatch a t) :
    GoodPatch a (s ∪ t) := by
  obtain ⟨C,hC,h⟩ := hs
  obtain ⟨D,hD,k⟩ := ht
  refine ⟨C+D,ENNReal.add_ne_top.mpr ⟨hC,hD⟩,fun p hp Z hZ => ?_⟩
  rcases hp with hp|hp
  · exact (h p hp Z hZ).trans (mul_le_mul_of_nonneg_right le_self_add (zero_le _))
  · exact (k p hp Z hZ).trans (mul_le_mul_of_nonneg_right le_add_self (zero_le _))

lemma ConnectedBy.trans [NeZero d] {x y z : Dir d}
    (h : ConnectedBy a x y) (k : ConnectedBy a y z) : ConnectedBy a x z := by
  obtain ⟨s,hs,C,hC,h₁⟩ := h
  obtain ⟨t,ht,D,hD,h₂⟩ := k
  obtain ⟨U,V,ho,hx,hv,hy,hi⟩ := mem_nhds_prod_iff'.mp hs
  obtain ⟨W,R,hw,hy',hr,hz,hj⟩ := mem_nhds_prod_iff'.mp ht
  haveI := surf_positive d
  have hp := (hv.inter hw).measure_pos (surf d) ⟨y,hy,hy'⟩
  refine ⟨U ×ˢ R,(ho.prod hr).mem_nhds ⟨hx,hz⟩,
    (surf d (V ∩ W))⁻¹ * (2*(C+D)*(surf d (V ∩ W)+1)),?_,?_⟩
  · exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hp.ne') (by finiteness)
  intro p hp' Z hZ
  apply average_fee (hv.inter hw).measurableSet hp (by finiteness)
  intro u hu
  exact combine_fee p.1 u p.2 (h₁ _ (hi (show (p.1,u) ∈ U ×ˢ V from ⟨hp'.1,hu.1⟩)) _ hZ)
    (h₂ _ (hj (show (u,p.2) ∈ W ×ˢ R from ⟨hu.2,hp'.2⟩)) _ hZ)

lemma whole_sphere (hd : 2 ≤ d) (h : ∀ x : Dir d, ConnectedBy a x x) :
    GoodPatch a (univ : Set (Pair d)) := by
  haveI : NeZero d := ⟨by omega⟩
  haveI := dir_preconnected hd
  have hh : ∀ x y : Dir d, ConnectedBy a x y := by
    refine reach_all (R:=fun x y : Dir d => ConnectedBy a x y) ?_ ?_ (fun _ _ _ h₁ h₂ => h₁.trans h₂)
    · intro x
      obtain ⟨s,hs,hg⟩ := h x
      obtain ⟨U,V,ho,hx,hv,hy,hi⟩ := mem_nhds_prod_iff'.mp hs
      filter_upwards [hv.mem_nhds hy] with z hz
      exact ⟨U ×ˢ V,(ho.prod hv).mem_nhds ⟨hx,hz⟩,hg.mono hi⟩
    · intro x
      obtain ⟨s,hs,hg⟩ := h x
      obtain ⟨U,V,ho,hx,hv,hy,hi⟩ := mem_nhds_prod_iff'.mp hs
      filter_upwards [ho.mem_nhds hx] with z hz
      exact ⟨U ×ˢ V,(ho.prod hv).mem_nhds ⟨hz,hy⟩,hg.mono hi⟩
  apply isCompact_univ.induction_on (p:=GoodPatch a)
  · exact ⟨0,ENNReal.zero_ne_top,fun p hp => False.elim hp⟩
  · exact fun _ _ h hg => hg.mono h
  · exact fun _ _ => GoodPatch.union
  · intro p _
    rw [nhdsWithin_univ]
    exact hh p.1 p.2

end P23081.V3

