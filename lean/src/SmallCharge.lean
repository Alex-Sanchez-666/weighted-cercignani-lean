import ReverseCharge
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {p : Phase d} {v : Vel d} {f g : Vel d → ℝ} {P : ℝ → ℝ} {r θ L R u : ℝ}
    {N : ℕ} {C : ℝ≥0∞}

lemma small_angle (hL : 1 ≤ L) (hb : r*θ < L) (hz : 0 ≤ r*θ) (hu : u ≤ r^2*θ^2) :
    u ≤ unitCost r θ * L^2 := by
  rw [unitCost,← mul_pow]
  rw [← mul_pow] at hu
  rcases le_total 1 ((r*θ)^2) with h|h
  · rw [min_eq_left h,one_mul]; exact hu.trans (pow_le_pow_left₀ hz hb.le 2)
  · rw [min_eq_right h]
    exact hu.trans (le_mul_of_one_le_right (sq_nonneg _) (by nlinarith))

lemma upfront_bound (h : Transfers P d N C L R) (hL : 1 ≤ L) (hR : 8*L ≤ R)
    (_hf : ∀ v, 0 ≤ f v) (hp : active f R g p) (hg : g p.1 ≤ 1) (hs : 4*maxwell p.1 ≤ f p.1)
    (hr : R/2 < r) (h₁ : r/4 ≤ ‖p.1‖) (h₂ : ‖p.1‖ ≤ 2*r)
    (hb : r*θ < L) (hz : 0 ≤ r*θ) (hu : u ≤ r^2*θ^2) :
    ENNReal.ofReal (P r) * (ENNReal.ofReal u * burnt f R g p) ≤
      ENNReal.ofReal (unitCost r θ) * upfront P f C L R p := by

  have ha := h.upper _ _ hr h₁ h₂
  rw [restoration _ (by linarith) (by linarith),cap_top] at ha
  have hi := ENNReal.ofReal_le_ofReal (small_angle hL hb hz hu)
  rw [ENNReal.ofReal_mul (by unfold unitCost; positivity)] at hi
  have hj : dens f p.1 ≤ 4 * devSq f p.1 := by
    simpa [dens,devSq,deviation,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4)]
      using ENNReal.ofReal_le_ofReal (high_dev (maxwell_pos _).le hs)
  have hh : ENNReal.ofReal (g p.1) ≤ 1 := ENNReal.ofReal_le_one.mpr hg
  rw [hp.val,upfront,outer,tailFn,indicator_of_mem (show p.1 ∈ {x | R < ‖x‖} from hp.1),
    weighted, ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4),ENNReal.ofReal_ofNat]
  refine (mul_le_mul ha (mul_le_mul hi (mul_le_mul_of_nonneg_right
    (mul_le_mul hh hj (zero_le _) (zero_le _)) (zero_le _)) (zero_le _) (zero_le _))
    (zero_le _) (zero_le _)).trans ?_
  exact le_of_eq (by ring)

end P23081.V3

