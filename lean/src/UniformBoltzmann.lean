import BeltFit
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

theorem belt_entropy (hd : 2 ≤ d) (H₀ Γ : ℝ) {ν₀ : ℝ} (hp : 0 < ν₀) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {γ ν : ℝ} {f : Density d} {D},
      BeltData H₀ Γ γ ν f D → ν₀ ≤ ν → entropy (bracket (γ+ν-2)) f ≤ C * D := by
  obtain ⟨A,hA,K,hK,hk⟩ := belt_spikes hd H₀ Γ hp
  obtain ⟨B,hB,hb⟩ := belt_weighted hd H₀ Γ
  refine ⟨ENNReal.ofReal (4*coreFee d A 1*2^Γ) * B + ENNReal.ofReal (2^Γ) * K,
    by finiteness,?_⟩
  intro γ ν f D a hn
  have h := belt_fit a.range.2 a.angle.2 a.hard
  have hh := h.entropy (fun x _ => by unfold bracket; positivity) (power_profile _)
    (power_profile _) (belt_ratio f hA) (fun _ hx => one_le_pow₀ hx) hA a.gas.pos
    (fun _ => le_rfl) a.gas.meas measurable_const
  have hz : fund (power (γ+ν)) 1 f (fun _ => 0) = 0 := by
    simp [fund,hotSlice,tailFn,indicator]
  rw [hz,mul_zero,add_zero] at hh
  rw [add_mul,mul_assoc _ B,mul_assoc _ K]
  exact hh.trans (add_le_add (mul_le_mul_of_nonneg_left (hb a) (zero_le _))
    (mul_le_mul_of_nonneg_left (hk a hn) (zero_le _)))

theorem uniform_boltzmann (hd : 2 ≤ d) (H₀ Γ : ℝ) {ν₀ : ℝ} (hp : 0 < ν₀) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {γ ν δ : ℝ} {f : Density d}, Gas H₀ f →
      γ ∈ Icc 0 Γ → ν ∈ Ico ν₀ 2 → 2 ≤ γ+ν → δ ∈ Ioc 0 1 →
      entropy (bracket (γ+ν-2)) f ≤ C * diss (product γ (grazingLaw d ν δ)) f := by
  obtain ⟨C,hC,hc⟩ := belt_entropy hd H₀ Γ hp
  refine ⟨C*8,by finiteness,?_⟩
  intro γ ν δ f hf hg hn hs he
  have hv := hp.le.trans hn.1
  rw [mul_assoc]
  exact hc ⟨hf,hg,⟨hv,hn.2.le⟩,hs,grazing_boltzmann hd hv hn.2 he γ hf.meas hf.pos⟩ hn.1

end P23081.V3

