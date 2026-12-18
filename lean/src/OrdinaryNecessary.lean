import TestComparison
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {b : Kernel} {γ H₀ : ℝ} {W P : ℝ → ℝ} {n : ℕ}

theorem ordinary_necessary (ha : AngularFamily d b) (hp : Profile P)
    (hc : PriceBound d (coupled γ b) logCost P n) (hw : Radial W) (h₀ : 0 < H₀)
    (h : Controls {f : Density d | Gas H₀ f} (coupled γ b) W) :
    Below (power 2) P ∧ Below W (quotientCost P) := by
  haveI : NeZero d := ⟨by have := ha.dim; omega⟩
  obtain ⟨k,hk,htest⟩ := h.real_test
  obtain ⟨g,e,K,J,A,s⟩ := power_supply d n
  obtain ⟨C,hC,hi⟩ := s.trial_upper ha hp hc
  obtain ⟨t,ht,hu,hh⟩ := choose_cold h₀ d
  obtain ⟨c,B,hc,hc',hB,hcold⟩ := core_positive (d:=d) hw ht
  obtain ⟨D,hD,hhot⟩ := s.pop.shell_entropy hw.toProfile (by norm_num : (1:ℝ)/4 < 1/2)
  obtain ⟨τ,hτ,hk',hm,he,hfee⟩ := choose_tail ht hh hc'
    (show 0 < k*B/4 by positivity) C (massFee d (trialMax d K)) e
  obtain ⟨L,F,hL,hF,hU⟩ := hi τ hτ
  have hv := share_class ht hu hτ hc hm he hfee
  have hsmall : ∀ᶠ R in atTop, F * hotShare d e t τ R ^ 2 < k*B/4 := by
    have hx := (tendsto_const_nhds (x:=F)).mul ((share_vanish d e t τ).pow 2)
    exact hx.eventually (gt_mem_nhds (by simp; positivity))

  suffices hpair : ∀ᶠ R : ℝ in atTop,
      power 2 R ≤ (L * spareHeat d e t τ / (k*B/2)) * P R ∧
      W R ≤ (2*L)/(k*D) * quotientCost P R from
    ⟨⟨_,by positivity,hpair.mono fun _ h => h.1⟩,⟨_,by positivity,hpair.mono fun _ h => h.2⟩⟩
  filter_upwards [hv,hsmall,hhot,share_pow he] with R hR hs hW hE
  let a := hotShare d e t τ R
  obtain ⟨hb,hb',hz,hfee'⟩ := hR
  have hr := zero_lt_one.trans_le hb.shell
  obtain ⟨u,hu⟩ := flight_center ha.dim hr.le
  have hg := hb.in_class s.pop ha.dim h₀ hu s.data.bounded hfee'
  have h₁ := hcold (f:=trial g u τ a t) (fun x => (mul_le_mul_of_nonneg_right hb'
    (cool_pos (zero_lt_one.trans ht) x).le).trans (hb.test_lower s.pop u x).1)
  have h₂ := hW hu hb hz
  have hd := hU hu hb
  have hp' := hp.pos R hb.shell
  have hw' := hb.hot
  have hy : 0 ≤ C*τ + L*(a*P R) + F*a^2 := by unfold a; positivity
  have hco := htest hg hy h₁ hd
  have hsh := htest hg hy h₂ hd
  constructor
  · apply cancel_core hp' (by positivity) hL hE
    unfold a at *
    linarith only [hco,hk',hs]
  · apply cancel_shell hb.hot hr (by positivity)
    unfold a at *
    linarith only [hsh,hco,hk',hs]

end P23081.V3

