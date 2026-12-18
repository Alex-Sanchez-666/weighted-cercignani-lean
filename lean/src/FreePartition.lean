import HotProfile
import BasicStability
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {b : Kernel} {γ H₀ : ℝ}

lemma AngularFamily.free_partition (h : AngularFamily d b) (hA : Profile (rawA d b γ))
    (hK : Profile (rawK d b γ)) (hk : Below (power 2) (rawK d b γ))
    (hw : WeightedBound (fixedClass (coupled γ b) {f : Density d | Gas H₀ f}) (rawA d b γ)) :
    MomentSplit (fixedClass (coupled γ b) {f : Density d | Gas H₀ f}) := by
  letI : NeZero d := ⟨by have := h.dim; omega⟩
  obtain ⟨C,hC,hc⟩ := hw
  obtain ⟨R,hR,K,hK',h₁⟩ := h.log_absorb hA hK zero_lt_one
  obtain ⟨A,hA',h₀⟩ := hk
  obtain ⟨r,hr⟩ := eventually_atTop.mp h₀
  have hs := hR.trans (le_max_left R r)
  intro k
  obtain ⟨D,hD,hd⟩ := poly_cold (d:=d) (H₀:=H₀) hs k
  refine ⟨ENNReal.ofReal (4*A)*(K+C)+D,by finiteness,fun {B f} hx => ?_⟩
  have hf : Gas H₀ f := hx.2
  refine ⟨_,hot_set_meas hf.meas (max R r),?_, (hd hf).trans le_add_self⟩
  have hh (s) (h' : max R r ≤ s) : s^2 ≤ A*rawK d b γ s := by
    simpa only [power,Real.rpow_two] using hr s ((le_max_right _ _).trans h')
  apply (hot_budget hf hs hA' hh).trans
  rw [add_mul]
  apply le_add_right
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (zero_le _)
  apply (h₁ _ (le_max_left _ _) hf).trans
  rw [one_mul,add_mul]
  refine add_le_add ?_ (hc hx)
  rw [hx.1]
  exact mul_le_mul_of_nonneg_left le_self_add (zero_le _)

end P23081.V3

