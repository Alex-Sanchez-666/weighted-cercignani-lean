import ProfileTransfer
import ResidualRate
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

def price (d : ℕ) (C : ℝ≥0∞) (L : ℝ) := 2 * (C*4*pathPrice d L)
def leakage (d N : ℕ) (C : ℝ≥0∞) (L : ℝ) :=
  2 * (C * 4 * (2 * residualRate d N (8*L) + C * escapeRate d L))

lemma price_finite (hd : 2 ≤ d) {C : ℝ≥0∞} (hc : C ≠ ⊤) (L : ℝ) :
    price d C L ≠ ⊤ := by
  have := pathPrice_fin hd L
  unfold price; finiteness

lemma leakage_decay (d N : ℕ) {C : ℝ≥0∞} (hc : C ≠ ⊤) :
    Tendsto (leakage d N C) atTop (𝓝 0) := by
  have h₁ := (residual_decay d N).comp (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 8))
  have h₂ := escape_decay d
  have h₃ := ENNReal.Tendsto.const_mul h₁ (a:=2) (Or.inr (by norm_num))
  have h₄ := ENNReal.Tendsto.const_mul h₂ (a:=C) (Or.inr hc)
  have h₅ := ENNReal.Tendsto.const_mul (h₃.add h₄) (a:=C*4) (Or.inr (by finiteness))
  have h₆ := ENNReal.Tendsto.const_mul h₅ (a:=2) (Or.inr (by norm_num))
  simpa only [mul_zero,add_zero,Function.comp_apply,id_eq] using h₆

def admissibleL (d : ℕ) (L : ℝ) := 1 ≤ L ∧ bath d ≤ L ∧ 2*π*bath d ≤ L

theorem eventually_L (d : ℕ) : ∀ᶠ L in atTop, admissibleL d L := by
  exact (eventually_ge_atTop _).and ((eventually_ge_atTop _).and (eventually_ge_atTop _))

variable {γ H₀ : ℝ} {b : Kernel} {f : Vel d → ℝ}
lemma Gas.bath_one (h : Gas H₀ f) : 1 ≤ 2 * slowMass f (bath d) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h.bath_mass (zero_le 2))
  rw [← ENNReal.ofReal_one,← ENNReal.ofReal_ofNat,← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

theorem AngularFamily.tail_step (a : AngularFamily d b) (h : Profile (rawA d b γ)) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∃ N : ℕ, ∀ L, admissibleL d L →
    ∀ n : ℝ≥0∞, ∀ {H₀ : ℝ} {f : Vel d → ℝ}, Gas H₀ f →
      tailCost f (capWt (rawA d b γ) n) (8*L) ≤
        price d C L * diss (coupled γ b) f +
        leakage d N C L * normCost f (capWt (rawA d b γ) n) := by
  haveI : NeZero d := ⟨by have := a.dim; omega⟩
  obtain ⟨C,_,hc,N,hN⟩ := h.weights d
  refine ⟨C,hc,N,?_⟩
  intro L hL n H₀ f hf
  obtain ⟨hl,hd,hld⟩ := hL
  have hk := path_tail a γ (hN n L (8*L) hl le_rfl) hc hl
    (by linarith : 8*bath d ≤ 8*L) le_rfl hld hf.meas hf.pos
    (h.cap_meas n) (h.band_meas n L) (residual_meas _ _) (band_raw_bound d γ n hl)
  rw [residual_total] at hk
  refine le_trans (le_mul_of_one_le_left' hf.bath_one) ?_
  rw [mul_assoc,mul_comm (slowMass f (bath d))]
  refine (mul_le_mul_of_nonneg_left hk (zero_le 2)).trans ?_
  unfold price leakage
  rw [mul_add,← mul_assoc 2 (C*4*pathPrice d L),← mul_assoc 2 (C*4*(2*residualRate d N (8*L) + C * escaped f L))]
  have hh := hf.escape_bound (by linarith : 0 < L)
  gcongr

end P23081.V3

