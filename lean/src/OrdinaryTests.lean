import FlatBackground
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {g : Vel d → ℝ} {e K J A τ a t R γ : ℝ} {n : ℕ}
    {P : ℝ → ℝ} {b : Kernel}

theorem OrdinarySupply.trial_upper (s : OrdinarySupply g e n K J A)
    (ha : AngularFamily d b) (hp : Profile P)
    (hc : PriceBound d (coupled γ b) logCost P n) :
    ∃ C : ℝ, 0 < C ∧ ∀ τ : ℝ, 0 < τ →
      ∃ L F : ℝ, 0 < L ∧ 0 < F ∧ ∀ {R a t : ℝ} {u : Vel d},
      ‖u‖ = R → Balanced d e R τ a t →
      diss (coupled γ b) (trial g u τ a t) ≤ ENNReal.ofReal (C*τ + L*(a*P R) + F*a^2) := by
  haveI : NeZero d := ⟨by have := ha.dim; omega⟩
  have hk := s.data.scale
  obtain ⟨C,hC,hbg⟩ := hc.background hp hk
  obtain ⟨E,hE,hdy⟩ := hp.comp
  refine ⟨3*C,by positivity,?_⟩
  intro τ hτ
  obtain ⟨J',hj,hf,hf'⟩ := s.bg_flat hτ
  obtain ⟨D,hD,hI⟩ := hc.ordinary hp (show 1 ≤ K+K by linarith) hj
  have ht := hp.pos 1 le_rfl
  refine ⟨6*D*E,2*D*P 1,by positivity,by positivity,?_⟩
  intro R a t u hu h
  have hB := ha.coupled_meas γ
  have hm := (h.stats s.pop hu).meas
  have hr := h.test_pos s.pop u
  have hg := (s.cold t h.low h.high).scaled h.cold_pos h.cold_le
  have hh := background_budget hB hm hg.meas s.data.meas hτ.le h.tail_le
    (cold_free ha γ hm hr (zero_lt_one.trans_le h.low) h.cold_pos.le)
    (hbg hm hr hg s.data) (hbg hm hr s.data hg) (hbg hm hr s.data s.data)
  have hi := s.bg_data hτ h
  have hj' := s.data.weaken (show K ≤ K+K by linarith)
  have he := hj'.displace u
  have hw := hj'.displace (-u)
  apply le_trans (Interaction.trio (hI hm hr R) hdy hD h.shell hu hB hm hr rfl
    hi.meas he.meas hw.meas h.hot.le h.hot_le hh
    ⟨hi,hf' h⟩ ⟨he,hf.displaced' _⟩ ⟨hw,hf.displaced' _⟩)
  apply ENNReal.ofReal_le_ofReal
  exact le_of_eq (by ring)

end P23081.V3

