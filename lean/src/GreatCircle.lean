import HaarSpin
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

open OrthogonalSpace
open scoped OrthogonalSpace

structure GreatCircle (d : ℕ) where
  a : Dir d
  b : Dir d
  perp : ⟪a.val,b.val⟫ = 0

lemma has_circle (hd : 2 ≤ d) : Nonempty (GreatCircle d) := by
  let i : Fin d := ⟨0,by omega⟩
  let j : Fin d := ⟨1,by omega⟩
  have h : i ≠ j := by simp [i,j]
  let k : Fin d → Dir d := fun m => ⟨EuclideanSpace.single m (1:ℝ),by simp⟩
  exact ⟨k i,k j,by simp [k,EuclideanSpace.inner_single_left,h]⟩

def GreatCircle.atAngle (c : GreatCircle d) (θ : ℝ) : Dir d :=
  ⟨cos θ • c.a.val + sin θ • c.b.val,by
    rw [Metric.mem_sphere,dist_zero_right]
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [norm_add_sq_real,norm_smul,norm_smul,unit_dir,unit_dir,
      real_inner_smul_left,real_inner_smul_right,c.perp]
    simp [Real.norm_eq_abs,sq_abs,cos_sq_add_sin_sq]⟩

@[fun_prop] lemma GreatCircle.cont (c : GreatCircle d) : Continuous c.atAngle := by
  apply continuous_induced_rng.mpr
  change Continuous (fun θ => cos θ • c.a.val + sin θ • c.b.val)
  fun_prop

lemma GreatCircle.chord (c : GreatCircle d) (x y : ℝ) :
    ⟪(c.atAngle x).val,(c.atAngle y).val⟫ = cos (y-x) := by
  simp only [atAngle,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    c.perp,show ⟪c.b.val,c.a.val⟫ = 0 from (real_inner_comm _ _).trans c.perp,dir_self,cos_sub]
  ring

@[simp] lemma GreatCircle.zero (c : GreatCircle d) : c.atAngle 0 = c.a := by
  apply Subtype.ext; simp [atAngle]

lemma GreatCircle.arc (c : GreatCircle d) {θ : ℝ} (ht : θ ∈ Icc 0 π) :
    V3.arc (c.a,c.atAngle θ) = θ := by
  have h := c.chord 0 θ
  rw [c.zero,sub_zero] at h
  exact (congrArg arccos h).trans (arccos_cos ht.1 ht.2)

end P23081.V3

