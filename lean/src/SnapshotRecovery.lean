import SnapshotFlow
open MeasureTheory Real Set Filter
namespace P23081
variable {d t : ℝ}

noncomputable def returnSector (d t : ℝ) {N : ℕ} (x : Sector N) : Sector N :=
  (rewind d t (evolve d ⟨N,x⟩ t)).2

theorem returnMeas (d t : ℝ) (N : ℕ) : Measurable (returnSector d t (N := N)) := by
  let flip := fun z : Sector N => (z.1,-z.2)
  have hf : Measurable flip := by unfold flip; fun_prop
  have he : Measurable (fun z : Sector N => sectorEvolve d N (z,t)) :=
    (sectorSpec d N).1.comp (measurable_id.prodMk measurable_const)
  exact hf.comp (he.comp (hf.comp he))

theorem snapshotRecoveredSet (hd : 0 < d) (t : ℝ) :
    MeasurableSet {y | snapshotBack d t (snapshotFlow d t y) = y} := by
  apply MeasurableSpace.map_def.mpr
  rw [Sigma.instMeasurableSpace,MeasurableSpace.measurableSet_iInf]
  intro N
  change MeasurableSet {x : Sector N |
    snapshotBack d t (snapshotFlow d t (forgetLabels ⟨N,x⟩)) = forgetLabels ⟨N,x⟩}
  have he : {x : Sector N |
      snapshotBack d t (snapshotFlow d t (forgetLabels ⟨N,x⟩)) = forgetLabels ⟨N,x⟩} =
      ⋃ p : Equiv.Perm (Fin N), {x | returnSector d t x = permuteSector p x} := by
    ext x
    simp only [mem_setOf_eq,snapshotFlowApply hd,snapshotBackApply hd,mem_iUnion]
    constructor
    · intro hh
      by_cases hx : x.1 ∈ allowed d N
      · exact matchSnapshot (x := x) (y := returnSector d t x) hd hx hh.symm
      have hz : (⟨N,x⟩ : Cloud) ∉ noOverlap d := hx
      have hr : rewind d t (evolve d ⟨N,x⟩ t) = ⟨N,x⟩ := by
        rw [evolveOutside hz,rewind,evolveOutside (show turnCloud ⟨N,x⟩ ∉ noOverlap d from hz),turnTwice]
      refine ⟨Equiv.refl _,?_⟩
      exact sigma_mk_injective (show (⟨N,returnSector d t x⟩ : Cloud) = ⟨N,x⟩ from hr)
    rintro ⟨p,hp⟩
    change forgetLabels ⟨N,returnSector d t x⟩ = _
    rw [hp,forgetPermute]
  rw [he]
  apply MeasurableSet.iUnion
  intro p
  exact measurableSet_eq_fun (returnMeas d t N) (by unfold permuteSector; fun_prop)

theorem nullCloudAC (d : ℝ) : initialLaw d maxwellLaw ≪ sectorVolume d := by
  let u := fun z : GasState => M z.1*M z.2
  have hm : Measurable M := by unfold M gaussian; fun_prop
  have he : profileLaw u = maxwellLaw.prod maxwellLaw := by
    rw [maxwellLaw,prod_withDensity hm.ennreal_ofReal hm.ennreal_ofReal,profileLaw]
    congr 1
    funext z
    exact ENNReal.ofReal_mul (Mpos z.1).le
  have hh := kineticReference d (show Measurable u by unfold u; fun_prop)
    (fun z => mul_pos (Mpos z.1) (Mpos z.2)) (maxwellInt.mul_prod maxwellInt)
  rw [he,poissonSplit] at hh
  rw [initialLaw,hardConditioned,← hh]
  intro E hE
  have hn : kineticRef (sectorVolume d) u E = 0 := withDensity_absolutelyContinuous _ _ hE
  rw [Measure.smul_apply,Measure.restrict_le_self.absolutelyContinuous hn,smul_zero]

theorem snapshotRecovered (hd : 0 < d) (ht : 0 ≤ t) :
    ∀ᵐ y ∂(initialLaw d maxwellLaw).map forgetLabels, snapshotBack d t (snapshotFlow d t y) = y := by
  apply (ae_map_iff forgetMeas.aemeasurable (snapshotRecoveredSet hd t)).mpr
  filter_upwards [(nullCloudAC d).ae_le (evolveLeftInverse hd ht)] with z hz
  rw [snapshotFlowApply hd,snapshotBackApply hd,hz]
end P23081
