import TrialEnvelope
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {b : Kernel} {P : ℝ → ℝ} {γ ρ η e K U B : ℝ}
    {g : Vel d → ℝ} {n : ℕ}

theorem HotSupply.trial_upper (s : HotSupply g e n K U B η)
    (ha : AngularFamily d b) (hp : Profile P) (hr : 0 < ρ) (hb : 0 < B)
    (he : 0 < η) (hu : η ≤ 2) (hc : PriceBound d (coupled γ b) (momentCost η) P n) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ R in atTop, ∀ {t : ℝ} {u : Vel d}, ‖u‖ = R →
      Balanced d e R 0 (rare ρ η R) t →
      diss (coupled γ b) (trial g u 0 (rare ρ η R) t) ≤ ENNReal.ofReal (L*(rare ρ η R * P R)) := by
  haveI : NeZero d := ⟨by have := ha.dim; omega⟩
  obtain ⟨J,hJ,hlog⟩ := s.log_envelope hr hb he
  obtain ⟨C,hC,hI⟩ := hc.exponential hp s.data.scale hJ he hu
  obtain ⟨E,hE,hdy⟩ := hp.comp
  have h₁ := hp.pos 1 le_rfl
  refine ⟨6*C*E+2*C*P 1,by positivity,?_⟩
  filter_upwards [hp.rare_le hr he] with R hR
  intro t u hx h
  have hm := (h.stats s.pop hx).meas
  have hB := ha.coupled_meas γ
  have hi := hlog hx h

  have hh : PairBudget (coupled γ b) (trial g u 0 (rare ρ η R) t)
      (background g 0 (rare ρ η R) t) (background g 0 (rare ρ η R) t) 0 := by
    rw [background,zero_smul,add_zero]
    exact cold_free ha γ hm hi.pos (zero_lt_one.trans_le h.low) h.cold_pos.le
  have hg := h.bg_zero s
  have hj := s.data.displace u
  have hk := s.data.displace (-u)
  apply le_trans (Interaction.trio (hI hm hi) hdy hC h.shell hx hB hm hi.pos rfl
    hg.meas hj.meas hk.meas h.hot.le h.hot_le hh hg hj hk)
  apply ENNReal.ofReal_le_ofReal
  linarith only [mul_le_mul_of_nonneg_left hR (mul_pos (mul_pos hC h₁) h.hot).le]

end P23081.V3

