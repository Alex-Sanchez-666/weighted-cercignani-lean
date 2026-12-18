import PeakTests
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}
variable {L : ℝ → ℝ}

lemma peak_model_profile (d : ℕ) (h : Profile L) : Profile (peakPrice d L) := by
  have he : peakPrice d L = fun x => ramp 1 L x + ramp 3 (peakEnv d) x := by
    ext x
    simp only [ramp,Real.rpow_one,peakPrice,peakAdd]
    norm_num
  rw [he]
  exact (h.ramp 1).sum ((peak_profile d).ramp 3)

theorem peak_rates (hd : 2 ≤ d) :
    RayCmp (rawA d (peakB d) 1) (peakPrice d (fun _ => 1)) ∧
    RayCmp (rawK d (peakB d) 1) (peakPrice d logRate) ∧
    RayCmp (rawQ d (peakB d) (momentCost 1) 1) (peakPrice d id) :=
  ⟨peak_unit.price hd,peak_log.price hd,peak_moment.price hd⟩

theorem peak_profiles (hd : 2 ≤ d) :
    Profile (rawA d (peakB d) 1) ∧ Profile (rawK d (peakB d) 1) ∧
    Profile (rawQ d (peakB d) (momentCost 1) 1) := by
  have ha := (peak_floor hd).law
  obtain ⟨hc,hk,hq⟩ := peak_rates hd
  have h₀ : Profile (fun _ => (1:ℝ)) := by
    rw [show (fun _ : ℝ => (1:ℝ)) = power 0 by ext x; simp [power]]; exact power_profile 0
  have h₁ : Profile (id : ℝ → ℝ) := by
    rw [show (id : ℝ → ℝ) = power 1 by ext x; simp [power]]; exact power_profile 1
  exact ⟨hc.profile (peak_model_profile d h₀) (ha.rawA_meas _),
    hk.profile (peak_model_profile d log_rate_profile) (ha.rawK_meas _),
    hq.profile (peak_model_profile d h₁) ((moment_charge _ _ _).raw_meas ha _)⟩
end P23081.V3

