import CutLimit
open MeasureTheory Real Set Filter
namespace P23081

noncomputable def symAngular (K : Kernel) (t : ℝ) :=
  max ((K.b t+K.b (π-t))/2) 0

theorem symAngularEq (K : Kernel) {t : ℝ} (ht : t ∈ Ioo 0 π) :
    symAngular K t = (K.b t+K.b (π-t))/2 := by
  have h₁ := K.pos t ⟨ht.1,ht.2.le⟩
  have h₂ := K.pos (π-t) ⟨sub_pos.mpr ht.2,sub_le_self _ ht.1.le⟩
  exact max_eq_left (by positivity)

theorem symAngularRev (K : Kernel) (t : ℝ) :
    symAngular K (π-t) = symAngular K t := by
  unfold symAngular
  rw [sub_sub_cancel,add_comm]

theorem symFold (K : Kernel) {t : ℝ} (ht : t ∈ Ioc 0 (π/2)) :
    folded (symAngular K) t = folded K.b t := by
  rw [folded,symAngularRev,symAngularEq K ⟨ht.1,by linarith [ht.2,pi_pos]⟩,folded]
  ring

theorem symWeighted (K : Kernel) :
    (fun t => t^2*folded (symAngular K) t) =ᵐ[volume.restrict (Ioc 0 (π/2))]
      fun t => t^2*folded K.b t := by
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [symFold K ht]

noncomputable def symmetricKernel (K : Kernel) : Kernel where
  γ := K.γ
  soft := K.soft
  b := symAngular K
  meas := by have := K.meas; unfold symAngular; fun_prop
  pos := fun _ _ => le_max_right _ _
  angular := K.angular.congr (symWeighted K).symm
  active := (integral_congr_ae (symWeighted K)).symm ▸ K.active

theorem symmetricWeight (K : Kernel) : weight (symmetricKernel K) =ᵐ[base] weight K := by
  filter_upwards [ae_angle] with z hz
  simp only [weight,symmetricKernel,symFold K hz]

theorem symmetricCollision (K : Kernel) :
    collisionMeasure (symmetricKernel K) = collisionMeasure K := by
  apply withDensity_congr_ae
  filter_upwards [symmetricWeight K] with z hz
  rw [hz]

theorem symmetricQ (K : Kernel) {g : R3 → ℝ} (hg : Measurable g) :
    sphereQ (symmetricKernel K) g = sphereQ K g := by
  rw [sphereQEq _ hg,sphereQEq _ hg,quadraticForm,quadraticForm,symmetricCollision]

theorem symmetricD (K : Kernel) {g : R3 → ℝ} (hg : Measurable g) :
    sphereD (symmetricKernel K) g = sphereD K g := by
  rw [sphereDEq _ hg,sphereDEq _ hg]
  apply integral_congr_ae
  filter_upwards [ae_angle] with z hz
  simp only [symmetricKernel,symFold K hz]
end P23081
