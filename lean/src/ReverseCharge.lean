import HotSlice
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {f : Vel d → ℝ} {P : ℝ → ℝ} {c t r L R : ℝ} {N : ℕ} {C : ℝ≥0∞}

def reinvest (P : ℝ → ℝ) (f : Vel d → ℝ) (B : Vel d → ℝ≥0∞) (C : ℝ≥0∞)
    (N : ℕ) (R : ℝ) (p : Phase d) :=
  8 * (C * outer (tailFn (R/8) (weighted f (wt P))) B p +
    outer (broad N R) (weighted f (wt P)) p)

def upfront (P : ℝ → ℝ) (f : Vel d → ℝ) (C : ℝ≥0∞) (L R : ℝ) (p : Phase d) :=
  ENNReal.ofReal (4*L^2)*C * outer (tailFn R (weighted f (wt P))) (dens f) p

abbrev Transfers (P : ℝ → ℝ) (d N : ℕ) (C : ℝ≥0∞) (L R : ℝ) :=
  TailWeights (capWt P ⊤) (bandWt P ⊤ L) (residual (d:=d) N R) C L R

lemma restoration (P : ℝ → ℝ) (hr : 1 ≤ r) (ht : 4*L ≤ r) :
    bandWt P ⊤ L r = ENNReal.ofReal (P r) := by
  rw [bandWt,indicator_of_mem (show r ∈ Ici (4*L) from ht),capWt,min_eq_left le_top,wt,max_eq_right hr]

@[simp] lemma cap_top (P : ℝ → ℝ) : capWt P ⊤ = wt P := by funext s; simp [capWt]


theorem reinvest_bound (h : Transfers P d N C L R) (hL : 1 ≤ L) (hR : 8*L ≤ R)
    (hf : ∀ v, 0 ≤ f v) {p : Phase d} (hr : R/2 < r)
    (h₁ : r/4 ≤ ‖p.1‖) (h₂ : ‖p.1‖ ≤ 2*r) (h₃ : ‖p.2‖ ≤ 2*r)
    (hc : c ≤ 1/2048) (ht : 0 ≤ t) (hh : t ≤ 64*‖p.1‖^2)
    {B : Vel d → ℝ≥0∞} (hb : ENNReal.ofReal (surcharge c t) * dens f p.2 ≤ B p.2) :
    ENNReal.ofReal (P r) * (ENNReal.ofReal (surcharge c t) * 4 *
      ENNReal.ofReal ((fluctPair f p)^2)) ≤ reinvest P f B C N R p := by
  have ha := h.upper _ _ hr h₁ h₂
  have hg := h.gauss p.1 p.2 _ hr h₁ h₂ h₃
  rw [restoration _ (by linarith) (by linarith),cap_top] at ha hg
  have hi := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hg (zero_le (ENNReal.ofReal (surcharge c t)))) (zero_le (devSq f p.2))
  have hj := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (broaden (R:=R) hc ht N p.1 hh) (zero_le (wt P ‖p.2‖))) (zero_le (devSq f p.2))
  rw [← mul_assoc (ENNReal.ofReal (surcharge c t)) (residual N R p.1)] at hi
  have he := mul_le_mul
    (mul_le_mul_of_nonneg_right ha (zero_le (devSq f p.1))) hb (zero_le _) (zero_le _)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pair_sq_le hf p)
    (zero_le _)) (zero_le _)).trans ?_
  rw [reinvest,outer,tailFn,indicator_of_mem (show p.1 ∈ {x | R/8 < ‖x‖} from (by
    change R/8 < ‖p.1‖; linarith)),outer]
  unfold weighted
  convert mul_le_mul_of_nonneg_left (add_le_add he (hi.trans hj)) (zero_le 8) using 1 <;> ring

end P23081.V3

