import OrthogonalSpace
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

namespace OrthogonalSpace

scoped instance topGroup : IsTopologicalGroup (Iso d) where
  continuous_inv := by
    apply continuous_iff_isClosed.mpr
    intro F hF
    let E := {p : Iso d × Iso d | p.1*p.2=1 ∧ p.2 ∈ F}
    have hE : IsClosed E :=
      (isClosed_eq (continuous_fst.mul continuous_snd) continuous_const).inter
        (hF.preimage continuous_snd)
    have he : (fun Q : Iso d => Q⁻¹) ⁻¹' F = Prod.fst '' E := by
      ext Q
      constructor
      · intro hx
        exact ⟨(Q,Q⁻¹),⟨mul_inv_cancel Q,hx⟩,rfl⟩
      rintro ⟨⟨R,S⟩,⟨hs,hf⟩,rfl⟩
      change R⁻¹ ∈ F
      rwa [inv_eq_of_mul_eq_one_right hs]
    rw [he]
    exact (hE.isCompact.image continuous_fst).isClosed

scoped instance measIso : MeasurableSpace (Iso d) := borel _
scoped instance borelIso : BorelSpace (Iso d) := ⟨rfl⟩

@[fun_prop] lemma act_cont : Continuous (fun p : Iso d × Dir d => turn p.1 p.2) := by
  apply continuous_induced_rng.mpr
  exact (asOp_cont.comp continuous_fst).clm_apply (continuous_subtype_val.comp continuous_snd)

def spins (d : ℕ) : Measure (Iso d) :=
  ((Measure.haar (G := Iso d)) univ)⁻¹ • Measure.haar

instance spinsProb : IsProbabilityMeasure (spins d) := by
  constructor
  rw [spins,Measure.smul_apply,smul_eq_mul,ENNReal.inv_mul_cancel
    (isOpen_univ.measure_pos (Measure.haar : Measure (Iso d)) univ_nonempty).ne' (measure_ne_top _ _)]

lemma spin_shift (R : Iso d) : MeasurePreserving (fun Q => R*Q) (spins d) (spins d) :=
  (measurePreserving_mul_left Measure.haar R).smul_measure _

end OrthogonalSpace

end P23081.V3

