import ShellAllocation
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {b : Kernel} {P Q : ℝ → ℝ} {γ H₀ D₀ : ℝ} {n : ℕ}

theorem energy_lower (ha : AngularFamily d b) (hp : Profile P)
    (hc : PriceBound d (coupled γ b) logCost P n)
    (h : Below P Q) (hq : ∀ᶠ s in atTop, 0 ≤ quotientCost Q s)
    (h₀ : 0 < H₀) (hd : 0 < D₀) :
    Below (tailScale (quotientCost Q)) (energyCeiling d (coupled γ b) H₀ D₀) := by
  have hi := ha.dim
  have hd' : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  obtain ⟨g,e,K,J,A,s,he⟩ := energetic_supply hi n
  have hK := s.data.scale
  have hS := massFee_ge d (show 0 ≤ trialMax d K by unfold trialMax; positivity)
  obtain ⟨δ,hδ,hsmall⟩ := low_heat hd' he (zero_le_one.trans hS) h₀
  obtain ⟨C,hC,hupper⟩ := s.trial_upper ha hp hc
  let τ := min δ (D₀/2/C)
  have hτ : 0 < τ := by unfold τ; positivity
  have hτ' : C*τ ≤ D₀/2 := by
    rw [mul_comm,← le_div_iff₀ hC]; exact min_le_right _ _
  obtain ⟨L,F,hL,hF,hprod⟩ := hupper τ hτ
  obtain ⟨E,hE,hcost⟩ := inexpensive hp h hq
  obtain ⟨ε,hε,hε'⟩ := shell_allocation hd hδ hL hF hE
  obtain ⟨c,hc,hout⟩ := s.pop.outside

  refine ⟨(c*ε)⁻¹,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℝ),hcost] with R hR hz
  obtain ⟨hk,S,hS,hw⟩ := hz
  have hx : 1 ≤ S := by linarith
  obtain ⟨a,ha',ha'',hs,hbill⟩ := hε' hx hk hw
  obtain ⟨t,hb,hfee⟩ := hsmall hτ.le (min_le_left _ _) ha' hx ha''
  obtain ⟨u,hu⟩ := flight_center hi (zero_le_one.trans hx)
  have hgas := hb.in_class s.pop hi h₀ hu s.data.bounded hfee
  have hpaid := (hprod hu hb).trans (ENNReal.ofReal_le_ofReal
    (show C*τ + L*(a*P S) + F*a^2 ≤ D₀ by linarith only [hbill,hτ']))
  have h₁ := hgas.test_energy hpaid (hout hR hS hu hb)
  rw [hs,← mul_assoc] at h₁
  rw [le_inv_mul_iff₀ (by positivity)]
  exact h₁

end P23081.V3

