import HiddenSelection
open MeasureTheory Real Set
namespace P23081
variable {s k : ℕ} {b : Bool}

theorem ContactPatch.regionImage (P : ContactPatch s k b) (d : ℝ) :
    P.region d = impactMap P.a P.v d P.j '' P.D := by
  ext z
  constructor
  · rintro ⟨r,hr,n,hn,hh,he⟩
    let p := splitPartner P.j z
    refine ⟨(p.2,p.1.2,r,n),hh,?_⟩
    have hf : freePartner P.a P.v d r p.1.2 n = p.1 := by
      refine Prod.ext ?_ rfl
      change p.1.1 + r • p.1.2 = P.a + r • P.v - d • n at he
      change P.a + r • (P.v-p.1.2) - d • n = p.1.1
      rw [smul_sub,eq_sub_iff_add_eq.mpr he]
      abel
    simp only [impactMap,hf,← splitPartnerInv]
    exact (splitPartner P.j).symm_apply_apply z
  rintro ⟨⟨y,w,r,n⟩,hp,rfl⟩
  obtain ⟨hr,hn⟩ := P.valid.regular _ _ _ _ hp
  simp only [region,partnerEvent,mem_setOf_eq,impactMap,← splitPartnerInv,
    MeasurableEquiv.apply_symm_apply]
  refine ⟨r,hr,n,hn,hp,?_⟩
  simp only [freePartner,smul_sub]
  abel

def ContactPatch.trim (P : ContactPatch s k b) (d : ℝ) {E : Set (GasTuple (k+1))}
    (hm : MeasurableSet E) : ContactPatch s k b where
  i := P.i
  j := P.j
  a := P.a
  v := P.v
  D := P.D ∩ impactMap P.a P.v d P.j ⁻¹' E
  valid := ⟨P.valid.meas.inter (hm.preimage (impactMapMeas _ _ _ _)),
    fun _ _ _ _ h => P.valid.side _ _ _ _ h.1,fun _ _ _ _ h => P.valid.regular _ _ _ _ h.1⟩

theorem ContactPatch.regionTrim (P : ContactPatch s k b) (d : ℝ)
    {E : Set (GasTuple (k+1))} (hm : MeasurableSet E) :
    (P.trim d hm).region d = P.region d ∩ E := by
  rw [regionImage,regionImage]
  exact image_inter_preimage _ _ _
end P23081
