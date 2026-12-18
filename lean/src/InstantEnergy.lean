import EnergyWeight
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {p : ℝ → ℝ} {H₀ γ : ℝ}

def InstantTail (d : ℕ) (H₀ : ℝ) (B : Kernel) (P : ℝ → ℝ) :=
  ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ᶠ R : ℝ in atTop, let m := lowerTail (quotientCost P) R
    0 < m ∧ ∀ f : Density d, Gas H₀ f →
      tailEnergy R f ≤ C * ENNReal.ofReal (1/m) * diss B f + ice R * iceMass d

theorem Angular.instant (ha : Angular d p) (hg : -(d:ℝ) < γ) (h₀ : 0 < H₀)
    (h : positiveRatio (K (beta d p) γ)) :
    InstantTail d H₀ (product γ p) (K (beta d p) γ) := by
  let P := rawK d (fun _ => p) γ
  let Q := K (beta d p) γ
  let W := fun s => quotientCost P (1+s)
  have hp : Profile P := (ha.profiles γ).2
  have hw : Radial W := hp.overSquare.plus
  have hb : Below W (quotientCost Q) := by
    refine ⟨1,zero_lt_one,?_⟩
    filter_upwards [eventually_ge_atTop (1:ℝ)] with s hs
    rw [one_mul]
    exact div_le_div_of_nonneg_left (hp.pos (1+s) (by linarith)).le
      (sq_pos_of_pos (by linarith)) (by nlinarith)
  obtain ⟨c,hc,hc',he⟩ := (ha.exact hg hw h₀).mpr ⟨h,hb⟩
  refine ⟨32*c⁻¹,by have := hc.ne'; finiteness,?_⟩
  filter_upwards [lowerTail_positive (ratio_iff.mp h),eventually_ge_atTop (3:ℝ)] with R hR hr
  let m := lowerTail (quotientCost Q) R
  have hm : 0 < m := hR
  have hf : ∀ s ≥ R, m/4 ≤ W s := by
    intro s hs
    have hq : ∀ x ≥ R, 0 ≤ quotientCost Q x := fun x hx =>
      div_nonneg (hp.pos (1+x) (by linarith)).le (sq_nonneg _)
    have hv : m ≤ Q s / s^2 := lowerTail_le_value hq hs
    change m/4 ≤ Q s/(1+s)^2
    have hs' : 0 < s := by linarith
    rw [le_div_iff₀ (by positivity)]
    linarith [(le_div_iff₀ (by positivity)).mp hv,
      mul_le_mul_of_nonneg_left (show (1+s)^2 ≤ 4*s^2 by nlinarith) hm.le]
  refine ⟨hm,?_⟩
  intro f hg'
  have h₁ := mul_le_mul_of_nonneg_left (he f hg') (zero_le c⁻¹)
  rw [← mul_assoc,ENNReal.inv_mul_cancel hc.ne' hc',one_mul] at h₁
  refine (energy_split hr (by positivity) hf f hg'.meas hw.meas).trans
    (add_le_add ?_ (cold_bound (by linarith) _))
  refine (mul_le_mul_of_nonneg_left h₁ (zero_le _)).trans ?_
  rw [show 8/(m/4) = 32*(1/m) by ring, ENNReal.ofReal_mul (by norm_num)]
  norm_num only [ENNReal.ofReal_ofNat]
  exact le_of_eq (by ring)

end P23081.V3

