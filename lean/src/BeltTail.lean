import BeltStep
import StabilityCriterion
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {ν δ t γ Γ L r H₀ : ℝ} {S : ℝ → ℝ} {f : Density d} {F : Phase d → ℝ}

variable {N : ℕ} {q : ℝ} {D : ℝ≥0∞}


lemma power_core {R : ℝ} (hR : 1 ≤ R) (hq : q ∈ Icc 0 (N:ℝ)) :
    ∀ x ≤ R, wt (power q) x ≤ ENNReal.ofReal (R^N) := by
  intro x hx
  apply ENNReal.ofReal_le_ofReal
  unfold power
  rw [← Real.rpow_natCast]
  exact (Real.rpow_le_rpow (le_trans zero_le_one (le_max_left 1 x))
    (max_le hR hx) hq.1).trans (Real.rpow_le_rpow_of_exponent_le hR hq.2)

theorem belt_tail (hd : 2 ≤ d) (N : ℕ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
    ∀ {γ ν q H₀ : ℝ} {f : Density d} {D}, GrazingBound γ ν f D → Gas H₀ f →
      ν ≤ 2 → q ∈ Icc 0 (N:ℝ) → q ≤ γ + ν →
      normCost f (wt (power q)) ≤ C * (D + baseH f) := by
  have he := (leakage_decay d N (spread_fin N)).eventually
    (gt_mem_nhds (show (0:ℝ≥0∞) < 2⁻¹ by norm_num))
  obtain ⟨L,hL,hlim⟩ := ((eventually_L d).and he).exists
  obtain ⟨Z,hZ,hz⟩ := local_control d (8*L)
  have hc := beltFee_fin hd N L
  let A := ENNReal.ofReal ((8*L)^N)
  have hA : A ≠ ⊤ := ENNReal.ofReal_ne_top
  refine ⟨2*(A*Z+beltFee d N L),by finiteness,?_⟩
  intro γ ν q H₀ f D a hf hn hq hm
  rw [normCost_limit (power_profile q) hf.meas]
  apply iSup_le; intro n
  have hx := hf.cap_cost_finite (power q) (ENNReal.natCast_ne_top n)
  rw [mul_assoc]
  apply absorb_half hx (le_of_lt hlim)
  conv_lhs => rw [normCost_tails (8*L)]
  have hb := (weighted_core_bound _ f hA
    (power_core (by linarith [hL.1] : 1 ≤ 8*L) hq) n).trans
    (mul_le_mul_of_nonneg_left (hz f) (zero_le _))
  rw [← mul_assoc] at hb
  refine (add_le_add hb (belt_step a hf hn hq hm hL n)).trans ?_
  rw [← add_assoc,add_comm (A*Z*_),mul_add (A*Z+beltFee d N L)]
  exact add_le_add (add_le_add
    (mul_le_mul_of_nonneg_right le_add_self (zero_le _))
    (mul_le_mul_of_nonneg_right le_self_add (zero_le _))) le_rfl

theorem belt_tail_absorb (hd : 2 ≤ d) {ε : ℝ≥0∞} (he : 0 < ε) :
    ∃ R : ℝ, 1 ≤ R ∧ ∃ K : ℝ≥0∞, K ≠ ⊤ ∧
    ∀ {γ ν H₀ : ℝ} {f : Density d} {D}, GrazingBound γ ν f D → Gas H₀ f →
      ν ≤ 2 → 2 ≤ γ + ν →
      tailCost f (wt (power 2)) R ≤ K * D + ε * normCost f (wt (power 2)) := by
  obtain ⟨L,hL,hlim⟩ := ((eventually_L d).and
    ((leakage_decay d 2 (spread_fin 2)).eventually (gt_mem_nhds he))).exists
  refine ⟨8*L,by linarith [hL.1],beltFee d 2 L,beltFee_fin hd 2 L,?_⟩
  intro γ ν H₀ f D a hf hn hm
  have hk := belt_step a hf hn (N:=2) (by norm_num) hm hL ⊤
  have hw : capWt (power 2) ⊤ = wt (power 2) := by funext x; simp [capWt]
  rw [hw] at hk
  exact hk.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hlim.le (zero_le _)))

end P23081.V3

