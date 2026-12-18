import EnergyUpper
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {b : Kernel} {P : ℝ → ℝ} {γ H₀ D₀ : ℝ} {p : ℝ → ℝ}

def SharpTail (d : ℕ) (B : Kernel) (H₀ D₀ : ℝ) (P : ℝ → ℝ) :=
  Comparable (energyCeiling d B H₀ D₀) (tailScale (quotientCost P)) ∧
    (Tendsto (energyCeiling d B H₀ D₀) atTop (𝓝 0) ↔ Tendsto (quotientCost P) atTop atTop)

theorem AngularFamily.sharp_tail (ha : AngularFamily d b) (hb : SecondBound d b)
    (hg : -(d:ℝ) < γ) (hA : Profile (rawA d b γ)) (hK : Profile (rawK d b γ))
    (hk : Comparable (rawK d b γ) P) (h₀ : 0 < H₀) (hd : 0 < D₀) :
    SharpTail d (coupled γ b) H₀ D₀ P := by
  have hq : ∀ᶠ s in atTop, 0 ≤ quotientCost P s := by
    obtain ⟨C,hC,hc⟩ := hk.1
    filter_upwards [hc,eventually_ge_atTop (1:ℝ)] with s hcs hs
    have hp := (hK.pos _ hs).trans_le hcs
    exact div_nonneg (pos_of_mul_pos_right hp hC.le).le (sq_nonneg _)
  obtain ⟨n,hn⟩ := (log_charge d b).price_bound ha hg (ha.mild_K hb hK)

  have hs : Comparable (energyCeiling d (coupled γ b) H₀ D₀) (tailScale (quotientCost P)) :=
    ⟨energy_upper ((ha.k_tight hA hK).weaken hk.2) hq H₀ D₀,
      energy_lower ha hK hn hk.1 hq h₀ hd⟩
  exact ⟨hs,uniform_energy_iff hq (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) hs⟩

theorem Angular.shell (ha : Angular d p) (hg : -(d:ℝ) < γ) (h₀ : 0 < H₀) (hd : 0 < D₀) :
    SharpTail d (product γ p) H₀ D₀ (K (beta d p) γ) := by
  obtain ⟨hA,hK⟩ := ha.profiles γ
  exact ha.family.sharp_tail ha.bounded hg hA hK hK.shift_cmp h₀ hd

theorem AngularFamily.shell (ha : AngularFamily d b) (hb : SecondBound d b)
    (hg : -(d:ℝ) < γ) (hA : Profile (rawA d b γ)) (hK : Profile (rawK d b γ))
    (h₀ : 0 < H₀) (hd : 0 < D₀) :
    SharpTail d (coupled γ b) H₀ D₀ (rawK d b γ) := by
  have hr : Below (rawK d b γ) (rawK d b γ) :=
    ⟨1,zero_lt_one,Eventually.of_forall fun _ => by simp⟩
  exact ha.sharp_tail hb hg hA hK ⟨hr,hr⟩ h₀ hd

end P23081.V3

