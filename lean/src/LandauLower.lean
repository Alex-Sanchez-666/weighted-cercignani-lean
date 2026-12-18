import ColdFlight
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {γ H₀ D₀ : ℝ}

theorem land_lower (hd : 2 ≤ d) (hg : -(d:ℝ) < γ) (h₀ : 0 < H₀) (hp : 0 < D₀) :
    Below (remaining (power γ)) (landCeiling d γ H₀ D₀) := by
  haveI : NeZero d := ⟨by omega⟩
  obtain ⟨δ,hδ,hsmall⟩ := cold_flight hd h₀
  obtain ⟨L,hL,hprod⟩ := landau_trial hg
  obtain ⟨ε,hε,hε'⟩ := shell_allocation hp hδ hL zero_lt_one
    (show 0 < (2:ℝ)^γ by positivity)
  obtain ⟨c,hc,hout⟩ := cold_outside d
  refine ⟨(c*ε)⁻¹,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℝ)] with R hR
  let S := 2*R
  have hr : 0 < R := by linarith
  have hs : 1 ≤ S := by unfold S; linarith
  have hw : power (γ+2) S ≤ (2:ℝ)^γ*S^2*(1+power γ R) := by
    rw [power,Real.rpow_add (zero_lt_one.trans_le hs),Real.rpow_two,power,
      show S^γ = (2:ℝ)^γ*R^γ by exact Real.mul_rpow (by norm_num) hr.le]
    linarith [show 0 ≤ (2:ℝ)^γ*S^2 by positivity]
  obtain ⟨a,ha,ha',ha'',hk⟩ := hε' hs (show 0 ≤ power γ R by unfold power; positivity) hw
  obtain ⟨u,hu⟩ := flight_center hd (zero_le_one.trans hs)
  obtain ⟨t,hb,hf⟩ := hsmall hu hs ha ha'
  have hu' := (hprod hu hb).trans (ENNReal.ofReal_le_ofReal
    (show L*(a*power (γ+2) S) ≤ D₀ by linarith only [hp,hk,sq_nonneg a]))
  have h := hf.land_test hu' (hout hR le_rfl hu hb)
  rw [ha'',← mul_assoc] at h
  rw [le_inv_mul_iff₀ (by positivity)]
  exact h

end P23081.V3

