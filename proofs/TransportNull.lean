import RaySaturation
open MeasureTheory Set Filter
namespace P23081
variable {d : ℝ} {P : Cloud → Prop}

theorem sectorAEiff (hd : 0 < d) :
    (∀ᵐ z ∂sectorVolume d, P z) ↔ ∀ n, ∀ᵐ z ∂sample volume n, P (packSector n z) := by
  rw [sectorVolume,poissonCloud,Measure.ae_sum_iff]
  apply forall_congr'
  intro n
  rw [← (packEmbedding n).ae_map_iff,ae_iff,ae_iff,Measure.smul_apply,smul_eq_mul]
  have hp : 0 < poissonWeight (d^2)⁻¹ n := by unfold poissonWeight; positivity
  rw [mul_eq_zero,or_iff_right hp.ne']

theorem endpointAE (hd : 0 < d) (t : ℝ) (hp : ∀ᵐ z ∂sectorVolume d, P z) :
    ∀ᵐ z ∂sectorVolume d, ∀ y w, RegularPath d 0 z.2.1 z.2.2 t y w → P ⟨z.1,y,w⟩ := by
  have hu : ∀ᵐ z ∂sectorVolume d, P (fly t z) :=
    (flyPreserving d t).quasiMeasurePreserving.ae hp
  apply (sectorAEiff hd).mpr
  intro n
  have hs := (sectorAEiff hd).mp hu n
  filter_upwards [rayAvoidAE (ae_iff.mp hs) hd] with z hz
  intro y w h
  have he : fly t (packSector n (intercept t y w)) = ⟨n,y,w⟩ := by
    have hh : drift (fun k => y k-t • w k) w t = y := by funext k; simp [drift]
    exact congrArg (fun x => (⟨n,x,w⟩ : Cloud)) hh
  have hh : P (fly t (packSector n (intercept t y w))) := not_not.mp (hz t y w h)
  rwa [he] at hh

theorem pathVolumeAC (hd : 0 < d) {t : ℝ} {F : Cloud → Cloud} (hf : Measurable F)
    {μ : Measure Cloud} (hm : μ ≪ sectorVolume d)
    (hr : ∀ᵐ z ∂μ, ∃ y w, RegularPath d 0 z.2.1 z.2.2 t y w ∧ F z = ⟨z.1,y,w⟩) :
    μ.map F ≪ sectorVolume d := by
  intro S hs
  let E := toMeasurable (sectorVolume d) S
  have he : sectorVolume d E = 0 := (measure_toMeasurable S).trans hs
  have hp : ∀ᵐ z ∂sectorVolume d, z ∉ E := by simpa [ae_iff] using he
  have hh : ∀ᵐ z ∂μ, F z ∉ E := by
    filter_upwards [hm.ae_le (endpointAE hd t hp),hr] with z hz h
    obtain ⟨y,w,hy,hw⟩ := h
    rw [hw]; exact hz y w hy
  apply measure_mono_null (subset_toMeasurable (sectorVolume d) S)
  rw [Measure.map_apply hf (measurableSet_toMeasurable _ _)]
  simpa only [ae_iff,not_not,preimage,E] using hh

def OffContact (d : ℝ) (z : Cloud) : Prop :=
  ∀ i j, i ≠ j → ‖z.2.1 i-z.2.1 j‖ ≠ d

theorem offContactAE (hd : 0 < d) : ∀ᵐ z ∂sectorVolume d, OffContact d z := by
  apply (sectorAEiff hd).mpr
  intro N
  change ∀ᵐ z ∂sample (volume : Measure GasState) N, ∀ i j, i ≠ j → ‖(z i).1-(z j).1‖ ≠ d
  simp only [ae_all_iff]
  intro i j _
  have hh : qc i j d 0 ≠ 0 := by simp [qc,sepX,hd.ne']
  filter_upwards [(rayC i j d).null (by unfold qc sepX; fun_prop) hh] with z hz
  intro he
  apply hz
  rw [qc,real_inner_self_eq_norm_sq,sepX,he,sub_self]
end P23081
