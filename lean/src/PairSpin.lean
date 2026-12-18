import HaarSpin
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

open OrthogonalSpace
open scoped OrthogonalSpace

def spinPair (Q : Iso d) (p : Pair d) : Pair d := (turn Q p.1,turn Q p.2)

lemma spinPair_preserves (Q : Iso d) : MeasurePreserving (spinPair Q) (surfPair d) (surfPair d) :=
  (turn_preserves Q).prod (turn_preserves Q)

@[simp] lemma arc_spinPair (Q : Iso d) (p : Pair d) : arc (spinPair Q p) = arc p := by
  unfold arc chord spinPair
  simp only [turn_val,LinearIsometryEquiv.inner_map_map]

lemma pair_transitive {p q : Pair d} (h : chord p = chord q) :
    ∃ Q : Iso d, spinPair Q p = q := by
  obtain ⟨Q,hQ⟩ := choose_turn p.1 q.1
  let K := (Submodule.span ℝ {Q p.2.val - q.2.val})ᗮ
  have hK : q.1.val ∈ K := by
    apply Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
    rw [inner_sub_right,sub_eq_zero]
    exact (show ⟪q.1.val,Q p.2.val⟫ = chord p by rw [← hQ,Q.inner_map_map]; rfl).trans h
  have hb : K.reflection (Q p.2.val) = q.2.val := Submodule.reflection_sub (by simp)
  refine ⟨Q.trans K.reflection,Prod.ext (Subtype.ext ?_) (Subtype.ext hb)⟩
  change K.reflection (Q p.1.val) = q.1.val
  rw [hQ]
  exact K.reflection_mem_subspace_eq_self hK

end P23081.V3

