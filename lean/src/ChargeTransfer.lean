import ActiveJump
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {b q : Kernel} {f g : Vel d → ℝ} {c R L γ : ℝ} {C : ℝ≥0∞} {N : ℕ}
    {B : Vel d → ℝ≥0∞}


def Pays (q : Kernel) (P : ℝ → ℝ) (c L R : ℝ) (f : Vel d → ℝ) (Z : Phase d → ℝ≥0∞) :=
  ∀ r θ t : ℝ, R/2 < r → θ ∈ front → L ≤ r*θ → 0 ≤ t → t ≤ q r θ →
    ∀ p : Phase d, r/4 ≤ ‖p.1‖ → ‖p.1‖ ≤ 2*r → r*θ/(2*π) ≤ ‖p.2‖ → ‖p.2‖ ≤ 2*r →
    ENNReal.ofReal (P r) * (ENNReal.ofReal (surcharge c t) * 4 *
      ENNReal.ofReal ((fluctPair f p)^2)) ≤ Z p

theorem Selection.transfer {Z : Phase d → ℝ≥0∞} (h : Selection q c R f g) (hc : 0 < c)
    (a : AngularFamily d b) (t : Charge d b q) (hL : admissibleL d L) (hR : 8*L ≤ R)
    (hf : ∀ v, 0 ≤ f v) (hb : Pays q (rawA d b γ) c L R f Z)
    (hA : Transfers (rawA d b γ) d N C L R) :
    Budget b q γ f (burnt f R g) (upfront (rawA d b γ) f C L R)
      Z (ENNReal.ofReal (2/c)) := by
  intro v r k σ ha
  set p := state v r.val k
  set y := state v r.val σ
  by_cases hp : active f R g p
  swap
  · rw [inactive hp,mul_zero]; exact zero_le _
  have hD : 8*bath d ≤ R := by linarith [hL.2.1]
  obtain ⟨h₁,_,hx,hy⟩ := far_state hD hR r hp.pair
  have hr : R/2 < r.val := by linarith [hp.1]
  have hr₁ : 1 ≤ r.val := by linarith [hL.1]
  have hu := t.pos (θ:=arc (k,σ)) r.property
  have hv := t.upper (θ:=arc (k,σ)) r.property
  have hs := h.hot hc t hp hr₁ hy ha
  have hw := ENNReal.ofReal_pos.mpr (a.raw_pos γ r.property).1
  rcases lt_or_ge (r.val * arc (k,σ)) L with hh|hh
  · apply le_add_left
    apply refund hw.ne' ENNReal.ofReal_ne_top
    refine le_trans ?_ (mul_le_mul_of_nonneg_left le_self_add (zero_le _))
    exact upfront_bound hA hL.1 hR hf hp (h.unit _).2 hs.1 hr
      (by linarith) (by linarith) hh (mul_nonneg r.property.le ha.1.le) hv

  · have ht : arc (k,σ) ∈ Icc (L/r.val) (π/2) :=
      ⟨(div_le_iff₀ r.property).mpr (by linarith),ha.2⟩
    obtain ⟨hy₁,hy₂,hy₃,_,hy₄⟩ := fast_bounds hD hR hL.2.2 r hp.pair ht
    have hk := mul_nonneg hu hp.2.1.le
    have hg := mul_le_of_le_one_right hu (h.unit p.1).2
    rw [hp.value hf hu]
    refine (active_jump hf v r k σ hc hk hs.2).trans (add_le_add le_rfl ?_)
    apply refund hw.ne' ENNReal.ofReal_ne_top
    have he : unitCost r.val (arc (k,σ)) = 1 := by
      rw [unitCost,← mul_pow]
      apply min_eq_left
      exact one_le_pow₀ (hL.1.trans hh)
    rw [he,ENNReal.ofReal_one,one_mul]
    exact le_add_left (hb _ _ _ hr ha hh hk hg _ hy₁ hy₂ hy₃ hy₄)

theorem Selection.budget (h : Selection q c R f g) (hc : 0 < c) (hc' : c ≤ 1/2048)
    (a : AngularFamily d b) (t : Charge d b q) (hL : admissibleL d L) (hR : 8*L ≤ R)
    (hf : ∀ v, 0 ≤ f v) (hb : Covered q c L f B)
    (hA : Transfers (rawA d b γ) d N C L R) :
    Budget b q γ f (burnt f R g) (upfront (rawA d b γ) f C L R)
      (reinvest (rawA d b γ) f B C N R) (ENNReal.ofReal (2/c)) := by
  apply h.transfer hc a t hL hR hf _ hA
  intro r θ s hr ha hh hk hg y hy₁ hy₂ hy₃ hy₄
  have hr₁ : 1 ≤ r := by linarith [hL.1]
  have hr' : 0 < r := by linarith
  exact reinvest_bound hA hL.1 hR hf hr hy₁ hy₂ hy₄ hc' hk
    (hg.trans ((t.upper hr').trans (kick_sq hr'.le ha hy₁)))
    (hb _ _ _ hr₁ ha hh hk hg _ hy₃)

end P23081.V3

