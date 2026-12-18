import SampleV3
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}
abbrev Dir (d : ℕ) := ↥(Metric.sphere (0 : Vel d) 1)
abbrev surf (d : ℕ) : Measure (Dir d) := (volume : Measure (Vel d)).toSphere
abbrev Pair (d : ℕ) := Dir d × Dir d
abbrev surfPair (d : ℕ) := (surf d).prod (surf d)
abbrev Iso (d : ℕ) := Vel d ≃ₗᵢ[ℝ] Vel d

@[simp] lemma unit_dir (k : Dir d) : ‖(k : Vel d)‖ = 1 := by simp
@[simp] lemma dir_self (k : Dir d) : inner ℝ (k : Vel d) (k : Vel d) = 1 := by
  rw [real_inner_self_eq_norm_sq, unit_dir, one_pow]

def turn (Q : Iso d) (k : Dir d) : Dir d := ⟨Q k,by simp⟩
@[simp] theorem turn_val (Q : Iso d) (k : Dir d) : (turn Q k).val = Q k := rfl

@[fun_prop] theorem continuous_turn (Q : Iso d) : Continuous (turn Q) :=
  (Q.continuous.comp continuous_subtype_val).subtype_mk _

theorem turn_preserves (Q : Iso d) : MeasurePreserving (turn Q) (surf d) (surf d) := by
  refine ⟨(continuous_turn Q).measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply (continuous_turn Q).measurable hs, Measure.toSphere_apply' _ ((continuous_turn Q).measurable hs),
      Measure.toSphere_apply' _ hs]
  congr 1
  have he : Ioo (0 : ℝ) 1 • (Subtype.val '' (turn Q ⁻¹' s)) =
      Q ⁻¹' (Ioo (0 : ℝ) 1 • (Subtype.val '' s)) := by
    ext x
    constructor
    · rintro ⟨t,ht,_,⟨k,hk,rfl⟩,rfl⟩
      exact ⟨t,ht,_,⟨turn Q k,hk,rfl⟩,(map_smul Q t k.val).symm⟩
    · rintro ⟨t,ht,_,⟨k,hk,rfl⟩,h⟩
      refine ⟨t,ht,_,⟨turn Q.symm k,?_,rfl⟩,?_⟩
      · have hh : turn Q (turn Q.symm k) = k := Subtype.ext (by simp)
        simpa [mem_preimage,hh] using hk
      · apply Q.injective
        rw [map_smul, turn_val, Q.apply_symm_apply]
        exact h
  rw [he]
  exact Q.measurePreserving.measure_preimage_emb Q.toHomeomorph.measurableEmbedding _

def rot (k : Dir d) : Iso d := (Submodule.span ℝ {(k : Vel d)}).reflection
def chord (p : Pair d) := inner ℝ p.1.val p.2.val
def arc (p : Pair d) := arccos (chord p)
def step (p : Pair d) : Pair d := (p.2, turn (rot p.2) p.1)

theorem rot_formula (k u : Dir d) :
    (turn (rot k) u).val = (2 * inner ℝ k.val u.val) • k.val - u.val := by
  simp [rot,Submodule.reflection_singleton_apply,mul_smul,two_smul]

@[fun_prop] theorem chord_cont : Continuous (chord (d:=d)) := by unfold chord; fun_prop
@[fun_prop] theorem arc_cont : Continuous (arc (d:=d)) := continuous_arccos.comp chord_cont
@[fun_prop] theorem step_cont : Continuous (step (d:=d)) := by
  refine continuous_snd.prodMk ?_
  apply continuous_induced_rng.mpr
  change Continuous (fun p : Pair d => (turn (rot p.2) p.1).val)
  simp_rw [rot_formula]
  fun_prop

@[simp] theorem step_chord (p : Pair d) : chord (step p) = chord p := by
  change inner ℝ p.2.val (turn (rot p.2) p.1).val = inner ℝ p.1.val p.2.val
  rw [rot_formula,inner_sub_right,real_inner_smul_right,dir_self,real_inner_comm p.2.val]
  ring

@[simp] theorem step_arc (p : Pair d) : arc (step p) = arc p := by simp [arc]

theorem step_preserves : MeasurePreserving (step (d:=d)) (surfPair d) (surfPair d) := by
  have hm := (step_cont (d:=d)).measurable
  refine ⟨hm, ?_⟩
  ext s hs
  rw [Measure.map_apply hm hs,Measure.prod_apply_symm (hm hs),Measure.prod_apply hs]
  apply lintegral_congr
  intro k
  exact (turn_preserves (rot k)).measure_preimage
    ((measurable_const.prodMk measurable_id hs).nullMeasurableSet)

end P23081.V3

