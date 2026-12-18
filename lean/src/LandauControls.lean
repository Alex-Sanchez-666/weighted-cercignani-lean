import LandauTrial
import OrdinaryNecessary
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {γ H₀ : ℝ} {W : ℝ → ℝ}

def LandauControls (d : ℕ) (H₀ γ : ℝ) (W : ℝ → ℝ) :=
  ∃ c : ℝ≥0∞, 0 < c ∧ c ≠ ⊤ ∧ ∀ f : Density d, Gas H₀ f →
    c * entropy W f ≤ landau γ f

lemma LandauControls.real_test (h : LandauControls d H₀ γ W) :
    ∃ k : ℝ, 0 < k ∧ ∀ {f : Density d} {x y : ℝ}, Gas H₀ f → 0 ≤ y →
      ENNReal.ofReal x ≤ entropy W f → landau γ f ≤ ENNReal.ofReal y → k*x ≤ y := by
  obtain ⟨c,hc,hc',he⟩ := h
  have hp := ENNReal.toReal_pos hc.ne' hc'
  refine ⟨c.toReal,hp,?_⟩
  intro f x y hf hy hx hd
  apply (ENNReal.ofReal_le_ofReal_iff hy).mp
  rw [ENNReal.ofReal_mul hp.le,ENNReal.ofReal_toReal hc']
  exact (mul_le_mul_of_nonneg_left hx (zero_le c)).trans ((he f hf).trans hd)

theorem landau_necessary (hd : 2 ≤ d) (hg : -(d:ℝ) < γ) (hw : Radial W) (h₀ : 0 < H₀)
    (h : LandauControls d H₀ γ W) :
    Below (power 2) (power (γ+2)) ∧ Below W (quotientCost (power (γ+2))) := by
  haveI : NeZero d := ⟨by omega⟩
  let P := power (γ+2)
  obtain ⟨k,hk,htest⟩ := h.real_test
  obtain ⟨L,hL,hi⟩ := landau_trial hg
  obtain ⟨t,ht,hu,hh⟩ := choose_cold h₀ d
  let e := (d:ℝ)/t^2
  have pop : Population (cool (d:=d) t) e := cold_pop ht.le
  have hm' : ∀ x : Vel d, cool t x ≤ t^d := fun x => (cool_upper ht.le x).trans
    (mul_le_of_le_one_right (by have := zero_lt_one.trans ht; positivity) (maxwell_one x))
  obtain ⟨c,B,hc,hc',hB,hcold⟩ := core_positive (d:=d) hw ht
  obtain ⟨D,hD,hhot⟩ := pop.shell_entropy hw.toProfile (by norm_num : (1:ℝ)/4 < 1/2)
  obtain ⟨τ,hτ,_,hm,he,hfee⟩ := choose_tail ht hh hc'
    (zero_lt_one : (0:ℝ) < 1) 1 (massFee d (trialMax d (t^d))) e
  have hv := share_class ht hu hτ hc hm he hfee
  suffices hpair : ∀ᶠ R : ℝ in atTop,
      power 2 R ≤ (L * spareHeat d e t τ / (k*B)) * P R ∧
      W R ≤ L/(k*D) * quotientCost P R from
    ⟨⟨_,by positivity,hpair.mono fun _ h => h.1⟩,⟨_,by positivity,hpair.mono fun _ h => h.2⟩⟩
  filter_upwards [hv,hhot,share_pow he] with R hR hW hE
  let a := hotShare d e t τ R
  obtain ⟨hb,hb',hz,hfee'⟩ := hR
  have hr := zero_lt_one.trans_le hb.shell
  obtain ⟨u,hu⟩ := flight_center hd hr.le
  have hf := hb.in_class pop hd h₀ hu hm' hfee'
  have h₁ := hcold (f:=trial (cool t) u τ a t) (fun x => (mul_le_mul_of_nonneg_right hb'
    (cool_pos (zero_lt_one.trans ht) x).le).trans (hb.test_lower pop u x).1)
  have h₂ := hW hu hb hz
  have hU := hi hu hb
  have hp' : 0 < P R := (power_profile _).pos R hb.shell
  have hw' : 0 < a := hb.hot
  have hy : 0 ≤ L*(a*P R) := by positivity
  have hco := htest hf hy h₁ hU
  have hsh := htest hf hy h₂ hU
  constructor
  · exact cancel_core hp' (mul_pos hk hB) hL hE hco
  · apply cancel_shell hb.hot hr (mul_pos hk hD)
    unfold a at *
    linarith only [hsh]

end P23081.V3

