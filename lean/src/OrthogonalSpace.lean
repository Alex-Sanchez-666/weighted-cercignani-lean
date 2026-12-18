import ArcVolume
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

abbrev RotOp (d : ℕ) := Vel d →L[ℝ] Vel d
def asOp (Q : Iso d) : RotOp d := Q.toLinearIsometry.toContinuousLinearMap

namespace OrthogonalSpace

scoped instance topIso : TopologicalSpace (Iso d) := .induced asOp inferInstance

lemma asOp_embedding : IsEmbedding (asOp (d:=d)) :=
  IsEmbedding.induced (fun Q R he => by
    ext x : 1
    exact DFunLike.congr_fun he x)

scoped instance t2 : T2Space (Iso d) := asOp_embedding.t2Space
scoped instance countableIso : SecondCountableTopology (Iso d) :=
  asOp_embedding.secondCountableTopology

lemma asOp_closed : IsClosed (range (asOp (d:=d))) := by
  have he : range (asOp (d:=d)) = ⋂ v : Vel d, {L : RotOp d | ‖L v‖ = ‖v‖} := by
    ext L
    rw [mem_iInter]
    constructor
    · rintro ⟨Q,rfl⟩ v
      exact Q.norm_map v
    intro h
    let F : Vel d →ₗᵢ[ℝ] Vel d := ⟨L.toLinearMap,h⟩
    exact ⟨F.toLinearIsometryEquiv rfl,by ext; rfl⟩
  rw [he]
  apply isClosed_iInter
  intro v
  exact isClosed_eq (continuous_id.clm_apply continuous_const).norm continuous_const

scoped instance compactIso : CompactSpace (Iso d) := by
  constructor
  rw [asOp_embedding.isCompact_iff,image_univ]
  apply (isCompact_closedBall (0 : RotOp d) 1).of_isClosed_subset asOp_closed
  rintro _ ⟨Q,rfl⟩
  rw [Metric.mem_closedBall,dist_zero_right]
  exact Q.toLinearIsometry.norm_toContinuousLinearMap_le

@[fun_prop] lemma asOp_cont : Continuous (asOp (d:=d)) := asOp_embedding.continuous

scoped instance mulIso : ContinuousMul (Iso d) := by
  constructor
  rw [asOp_embedding.isInducing.continuous_iff]
  exact (asOp_cont.comp continuous_fst).mul (asOp_cont.comp continuous_snd)

end OrthogonalSpace

end P23081.V3

