import ExponentialTests
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {b : Kernel} {P W : ℝ → ℝ} {γ η a H₀ M : ℝ} {n : ℕ}

theorem exponential_necessary (ha : AngularFamily d b) (hp : Profile P)
    (hc : PriceBound d (coupled γ b) (momentCost η) P n) (hw : Radial W) (h₀ : 0 < H₀)
    (hx : 0 < a) (he : 0 < η) (hu : η ≤ 2) (hcap : η = 2 → a < 1/2)
    (hM : moment a η (maxwell (d:=d)) < ENNReal.ofReal M)
    (h : Controls {f : Density d | expGas H₀ a η M f} (coupled γ b) W) :
    Below W (quotientCost P) := by
  obtain ⟨k,hk,htest⟩ := h.real_test
  obtain ⟨ρ,δ,B,A,hroom⟩ := choose_room hx hcap
  have hB := hroom.posB hx
  have hr := (hroom.posA hx).trans hroom.less
  obtain ⟨g,e,K,U,s⟩ := stretch_supply d n hB he hu
  obtain ⟨L,hL,hupper⟩ := s.trial_upper ha hp hr hB he hu hc
  obtain ⟨q,hq,hweight⟩ := hroom.shell hu
  obtain ⟨D,hD,hhot⟩ := s.pop.shell_entropy hw.toProfile hq
  refine ⟨L/(k*D),by positivity,?_⟩
  filter_upwards [s.gas hroom ha.dim hx he h₀ hM,hupper,hweight,hhot] with R hh hU hz hW

  obtain ⟨hb,hf⟩ := hh
  have hR := zero_lt_one.trans_le hb.shell
  obtain ⟨u,hu⟩ := flight_center ha.dim hR.le
  have hy := mul_pos hL (mul_pos hb.hot (hp.pos R hb.shell))
  have hi := htest (hf u hu) hy.le (hW hu hb hz) (hU hu hb)
  rw [← mul_assoc k D] at hi
  exact cancel_shell hb.hot hR (mul_pos hk hD) hi

theorem AngularFamily.exponential_only (ha : AngularFamily d b) (hb : SecondBound d b)
    (hg : -(d:ℝ) < γ) (hQ : Profile (rawQ d b (momentCost η) γ)) (hw : Radial W) (h₀ : 0 < H₀)
    (hx : 0 < a) (he : 0 < η) (hu : η ≤ 2) (hcap : η = 2 → a < 1/2)
    (hM : moment a η (maxwell (d:=d)) < ENNReal.ofReal M)
    (h : Controls {f : Density d | expGas H₀ a η M f} (coupled γ b) W) :
    Below W (quotientCost (rawQ d b (momentCost η) γ)) := by
  obtain ⟨n,hn⟩ := (moment_charge d b η).price_bound ha hg (ha.mild_Q hb he hQ)
  exact exponential_necessary ha hQ hn hw h₀ hx he hu hcap hM h

end P23081.V3

