import VelocityMass
open MeasureTheory Real Set Filter
namespace P23081
variable {g : R3 → ℝ} {x y : R3}

open Metric Topology
variable {A : VelocityMap} {ρ : R3 → ℝ} {S : Set SpinDomain} {W : Set R3} {k D : ℝ}

noncomputable def Mixes.average (ha : Mixes A) (ρ g : R3 → ℝ) (p : SpinDomain) :=
  ∫ z, ha.kernel ρ p.1 p.2 z * g z

theorem Mixes.bounds (ha : Mixes A) (hr : HasCompactSupport ρ) (hs : IsCompact S) :
    ∃ W : Set R3, IsCompact W ∧ ∀ p ∈ S, ∀ g, ha.average ρ g p =
      ∫ z in W, ha.kernel ρ p.1 p.2 z * g z := by
  obtain ⟨W,hW,h⟩ := ha.kernelSupport hr (hs.image continuous_fst) (hs.image continuous_snd)
  refine ⟨W,hW,?_⟩
  intro p hp f
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro z hz
  rw [h _ ⟨p,hp,rfl⟩ _ ⟨p,hp,rfl⟩ z hz,zero_mul]

theorem velocityTest (hW : IsCompact W) (hg : EnergyUnit k g) {H : R3 → ℝ}
    (he : ∀ z ∈ W, |H z| ≤ D) :
    |∫ z in W, H z*g z| ≤ D * ∫ z in W, |g z| := by
  rw [← Real.norm_eq_abs,← integral_const_mul]
  apply norm_integral_le_of_norm_le
    ((hg.1.abs.continuousOn.integrableOn_compact hW).const_mul D)
  filter_upwards [ae_restrict_mem hW.measurableSet] with z hz
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_mul_of_nonneg_right (he z hz) (abs_nonneg _)

theorem Mixes.pointBound (ha : Mixes A) (hr : Continuous ρ) (ht : HasCompactSupport ρ)
    (k : ℝ) (p : SpinDomain) : ∃ B : ℝ, ∀ g, EnergyUnit k g → |ha.average ρ g p| ≤ B := by
  obtain ⟨W,hW,h⟩ := ha.bounds ht (isCompact_singleton (x := p))
  obtain ⟨B,hB,hb⟩ := velocityMass k hW
  have hc : Continuous (ha.kernel ρ p.1 p.2) :=
    (ha.kernelContinuous hr).comp (continuous_const.prodMk continuous_id)
  obtain ⟨D,hD⟩ := hW.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨|D| * B,?_⟩
  intro f hf
  rw [h p rfl f]
  exact (velocityTest hW hf (fun z hz => (Real.norm_eq_abs _).symm.le.trans
    ((hD z hz).trans (le_abs_self _)))).trans (mul_le_mul_of_nonneg_left (hb f hf) (abs_nonneg _))
end P23081
