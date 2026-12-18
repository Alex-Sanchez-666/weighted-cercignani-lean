import ErrorDecay
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

def stepFee (n : ℕ) := ENNReal.ofReal (1/((n:ℝ)+1))

lemma stepFee_decay : Tendsto stepFee atTop (𝓝 0) := by
  simpa only [stepFee, ENNReal.ofReal_zero] using
    ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat

lemma stepFee_pos (n : ℕ) : 0 < stepFee n := ENNReal.ofReal_pos.mpr (by positivity)
lemma stepFee_one (n : ℕ) : stepFee n ≤ 1 :=
  ENNReal.ofReal_le_one.mpr (div_le_self zero_le_one (by linarith [Nat.cast_nonneg (α:=ℝ) n]))

variable {X : Regime d} {H₀ γ : ℝ}

lemma base_counter (hX : ¬BaseStable X) (n : ℕ) :
    ∃ B f, X B f ∧ 0 < baseH f ∧ diss B f ≤ stepFee n * baseH f := by
  unfold BaseStable at hX
  push Not at hX
  obtain ⟨B,f,hf,hg⟩ := hX (stepFee n)⁻¹ (ENNReal.inv_ne_top.mpr (stepFee_pos n).ne')
  refine ⟨B,f,hf,lt_of_le_of_lt (zero_le _) hg,?_⟩
  have h := mul_le_mul_of_nonneg_left hg.le (zero_le (stepFee n))
  rwa [← mul_assoc, ENNReal.mul_inv_cancel (stepFee_pos n).ne'
    (by unfold stepFee; finiteness),one_mul] at h

lemma normalize_exists {f : Vel d → ℝ} (h : Gas H₀ f) (hp : 0 < baseH f) :
    ∃ t : ℝ, 0 < t ∧ baseH f = ENNReal.ofReal (t^2) := by
  have he : baseH f = ENNReal.ofReal (mass2 (localRoot f)) := h.local_sq.cost
  rw [he] at hp
  have hq := ENNReal.ofReal_pos.mp hp
  exact ⟨_,Real.sqrt_pos.mpr hq,by rw [Real.sq_sqrt hq.le,he]⟩

theorem StabilityData.stable (h : StabilityData X H₀ γ) : BaseStable X := by
  by_contra hx
  choose B f hf hp hd using base_counter hx
  have hg (n) := h.gas (hf n)
  haveI : NeZero d := ⟨by have := (hg 0).dim; omega⟩
  choose t ht he using fun n => normalize_exists (hg n) (hp n)
  have hl (n) : diss (B n) (f n) ≤ baseH (f n) :=
    (hd n).trans (mul_le_of_le_one_left (zero_le _) (stepFee_one n))
  have hd' : Tendsto (fun n => diss (B n) (f n)) atTop (𝓝 0) := by
    have hh := ENNReal.Tendsto.mul_const stepFee_decay (Or.inr (by finiteness : (2:ℝ≥0∞) ≠ ⊤))
    rw [zero_mul] at hh
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh (fun _ => zero_le _)
      (fun n => (hd n).trans (mul_le_mul_of_nonneg_left
        ((baseH_le _).trans (hg n).deviation_bound) (zero_le _)))
  obtain ⟨C,hC,hc⟩ := h.rotate
  have hr (n) := hc (hf n)
  have hz := base_tendsto hg (gas_converges hg (h.energy B f hf hd') (gas_close hg hC hr hd'))
  have hk := h.core.tight hf ht he hl
  exact perturb_contradiction hg ht he
    (normalize_spin hg ht he hz hC hr hd stepFee_decay hk) hk (h.error.decay hf ht he hl hz)

def StrongStable (X : Regime d) (P : ℝ → ℝ) :=
  ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {B f}, X B f → normCost f (wt P) ≤ C * diss B f

theorem WeightedBound.stability {P : ℝ → ℝ} (h : WeightedBound X P) (hk : BaseStable X) :
    StrongStable X P := by
  obtain ⟨C,hC,hc⟩ := h
  obtain ⟨A,hA,ha⟩ := hk
  refine ⟨C*(1+A),by finiteness,fun {B f} hf => ?_⟩
  refine (hc hf).trans ((mul_le_mul_of_nonneg_left (add_le_add le_rfl (ha hf)) (zero_le _)).trans ?_)
  rw [mul_assoc C (1+A),add_mul,one_mul]

end P23081.V3

