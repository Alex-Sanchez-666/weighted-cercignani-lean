import ThermalEntropy
import ThermalMix
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}
variable {a R H₀ : ℝ}

lemma HeatTest.phi_cap (h : HeatTest a R) (x : Vel d) :
    maxwell x * phi (heatTest a R x / maxwell x) ≤
      (1-a)*coolInfo (heatScale a R) x + a*coolInfo R⁻¹ x := by
  have hm := maxwell_pos x
  have hi := phi_blend (div_pos (cool_pos h.positive x) hm)
    (div_pos (cool_pos (inv_pos.mpr h.warm) x) hm) h.mass
  change maxwell x * phi (((1-a)*cool (heatScale a R) x + a*cool R⁻¹ x)/maxwell x) ≤ _
  rw [add_div,mul_div_assoc,mul_div_assoc a]
  unfold coolInfo
  linarith only [mul_le_mul_of_nonneg_left hi hm.le]

theorem HeatTest.entropy_cap [NeZero d] (h : HeatTest a R) :
    entropy (power 0) (heatTest (d:=d) a R) ≤ ENNReal.ofReal (heatCeiling d a R) := by
  obtain ⟨hi,he⟩ := coolInfo_int (d:=d) h.positive
  obtain ⟨hj,hf⟩ := coolInfo_int (d:=d) (inv_pos.mpr h.warm)
  let F := fun x : Vel d => (1-a)*coolInfo (heatScale a R) x + a*coolInfo R⁻¹ x
  have hm : Integrable F := (hi.const_mul (1-a)).add (hj.const_mul a)
  have hp : ∀ᵐ x ∂volume, 0 ≤ F x := Eventually.of_forall fun x =>
    (mul_nonneg (maxwell_pos _).le
      (phi_nonneg (div_nonneg (h.pos x).le (maxwell_pos _).le))).trans (h.phi_cap x)
  rw [← Hfield_int]
  apply le_trans (b:=∫⁻ x, ENNReal.ofReal (F x))
  · exact lintegral_mono fun x => ENNReal.ofReal_le_ofReal (h.phi_cap x)
  rw [← ofReal_integral_eq_lintegral_ofReal hm hp]
  unfold F
  rw [integral_add (hi.const_mul _) (hj.const_mul _),integral_const_mul,integral_const_mul,
    he,hf,h.ceiling]

theorem HeatTest.gas (h : HeatTest a R) (hd : 2 ≤ d)
    (h₀ : 0 < H₀) (hc : heatCeiling d a R ≤ H₀) :
    Gas H₀ (heatTest (d:=d) a R) := by
  haveI : NeZero d := ⟨by omega⟩
  refine h.stats.gas hd h₀ ?_ (h.entropy_cap.trans (ENNReal.ofReal_le_ofReal hc))
  intro x
  simp [heatTest,twoMix,cool_even]
end P23081.V3

