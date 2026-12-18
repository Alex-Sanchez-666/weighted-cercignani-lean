import RadialMoments
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {F : ℝ → V} {p : R3 → ℝ} {m L q γ ν j : ℝ} {b : ℝ → ℝ}

def massEnergy (F : ℝ → V) (r : ℝ) := ((1:ℝ),r^2,F r)

lemma add_mass_energy (h : Capped L (tiltM p)) (hi : Integrable (changeField F p)) :
    Integrable (changeField (massEnergy F) p) ∧
    (∫ x, changeField (massEnergy F) p x) = (0,0,∫ x, changeField F p x) := by
  letI := FiniteDimensional.complete ℝ V
  let U := fun x => tiltM p x - maxwell x
  let K := fun x => ‖x‖^2 * tiltM p x - ‖x‖^2 * maxwell x
  have h0 : Integrable U := h.massInt.sub M_int
  have h2 : Integrable K := h.energyInt.sub M_normal.energyInt
  have hu : (∫ x, U x) = 0 := by
    unfold U
    rw [integral_sub h.massInt M_int,h.mass,M_mass,sub_self]
  have hk : (∫ x, K x) = 0 := by
    unfold K
    rw [integral_sub h.energyInt M_normal.energyInt,h.energy,M_normal.energy,sub_self]
  have he : changeField (massEnergy F) p = fun x => (U x,K x, changeField F p x) := by
    funext x
    change ((tiltM p x - maxwell x) * 1,(tiltM p x - maxwell x) * ‖x‖^2,
      changeField F p x) = (U x,K x,changeField F p x)
    simp only [U,K,one_mul,mul_sub,mul_comm,sub_mul]
  rw [he]
  refine ⟨h0.prodMk (h2.prodMk hi),?_⟩
  rw [integral_pair h0 (h2.prodMk hi),integral_pair h2 hi,hu,hk]

omit [FiniteDimensional ℝ V] in
lemma physical_profiles (ha : AnalyticOnNhd ℝ F (Ioi 0)) :
    AnalyticOnNhd ℝ (massEnergy F) (Ioi 0) ∧
    represented (massEnergy F) (fun _ => 1) ∧
    represented (massEnergy F) (fun r => r^2) := by
  refine ⟨fun x hx => ?_,⟨ContinuousLinearMap.fst ℝ ℝ (ℝ × V),fun _ _ => rfl⟩,
    ⟨(ContinuousLinearMap.fst ℝ ℝ V).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × V)),fun _ _ => rfl⟩⟩
  have hi : AnalyticAt ℝ (fun r : ℝ => r^2) x :=
    (show AnalyticAt ℝ (fun r : ℝ => r) x from analyticAt_id).pow 2
  exact (analyticAt_const (v:=(1:ℝ))).prod (hi.prod (ha x hx))

theorem physical_matches (ha : MomentProfiles F) (h : Capped L (tiltM p)) :
    Matches (profiles (massEnergy F)) p ↔
      Integrable (changeField F p) ∧ (∫ x, changeField F p x) = 0 := by
  have hi := change_field_int ha h
  obtain ⟨hu,hv⟩ := add_mass_energy h hi
  rw [moment_convention hu,hv]
  exact ⟨fun he => ⟨hi,congrArg (fun z => z.2.2) he⟩,fun he => by rw [he.2]; rfl⟩

end P23081.V3

