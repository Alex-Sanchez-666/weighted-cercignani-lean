import CloudDrift
open MeasureTheory Real Set Filter
namespace P23081
variable {N : ℕ}

theorem clearSectorOpen (d T : ℝ) :
    IsOpen {z : Sector N | ∀ u ∈ Icc 0 T, drift z.1 z.2 u ∈ allowed d N} := by
  let S : Set (Sector N × Icc (0:ℝ) T) :=
    {p | drift p.1.1 p.1.2 p.2 ∈ allowed d N}
  have ho : IsOpen S := by
    change IsOpen {p : Sector N × Icc (0:ℝ) T | ∀ i j, i ≠ j →
      d < ‖drift p.1.1 p.1.2 p.2 i - drift p.1.1 p.1.2 p.2 j‖}
    simp only [setOf_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      isOpen_iInter_of_finite fun _ => isOpen_lt continuous_const (by unfold drift; fun_prop)
  have he : {z : Sector N | ∀ u ∈ Icc 0 T, drift z.1 z.2 u ∈ allowed d N} =
      (Prod.fst '' Sᶜ)ᶜ := by
    ext z
    constructor
    · rintro h ⟨⟨y,u⟩,hy,rfl⟩
      exact hy (h u u.property)
    intro h u hu
    by_contra hn
    exact h ⟨(z,⟨u,hu⟩),hn,rfl⟩
  rw [he]
  exact (isClosedMap_fst_of_compactSpace _ ho.isClosed_compl).isOpen_compl

def clearCloud (d T : ℝ) : Set Cloud :=
  {z | ∀ u ∈ Icc 0 T, fly u z ∈ noOverlap d}

theorem clearCloudMeas (d T : ℝ) : MeasurableSet (clearCloud d T) := by
  rw [Sigma.instMeasurableSpace,MeasurableSpace.measurableSet_iInf]
  intro N
  exact (clearSectorOpen (N := N) d T).measurableSet

theorem clearVolume (d T : ℝ) : MeasurePreserving (fly T)
    ((sectorVolume d).restrict (clearCloud d T))
    ((sectorVolume d).restrict ((fly (-T)) ⁻¹' clearCloud d T)) := by
  have h := (flyPreserving d T).restrict_preimage (flyMeas (-T) (clearCloudMeas d T))
  rwa [show fly T ⁻¹' (fly (-T) ⁻¹' clearCloud d T) = clearCloud d T by
    ext z; simp only [mem_preimage,flyInverse]] at h

theorem clearRegular {d T : ℝ} {z : Cloud} (ht : 0 ≤ T) (hz : z ∈ clearCloud d T) :
    RegularPath d 0 z.2.1 z.2.2 T (fly T z).2.1 z.2.2 := by
  have h : ∀ u ∈ Icc 0 (T-0), drift z.2.1 z.2.2 u ∈ allowed d z.1 := by
    rw [sub_zero]; exact hz
  have hr := RegularPath.flight (d := d) z.2.1 z.2.2 ht
    (fun u hu i j hij => (h u hu i j hij).le) (fun u hu => h u (Ioo_subset_Icc_self hu))
  rw [sub_zero] at hr
  exact hr
end P23081
