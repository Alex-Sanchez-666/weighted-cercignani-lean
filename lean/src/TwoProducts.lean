import MomentTransfer
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {P : ℝ → ℝ} {f : Vel d → ℝ} {a η L R : ℝ} {C K : ℝ≥0∞}

def expReturn (P : ℝ → ℝ) (f : Vel d → ℝ) (C K : ℝ≥0∞) (a η : ℝ) (p : Phase d) :=
  8 * (K * outer (fuel a η f) (weighted f (wt P)) p +
    C * outer (weighted f (wt P)) (broad 0 0) p)

lemma opposite_product (hf : ∀ v, 0 ≤ f v) (p : Phase d) :
    ENNReal.ofReal ((fluctPair f p)^2) ≤
      2 * (devSq f p.2 * dens f p.1 + mm p.2 * devSq f p.1) := by
  have he := pair_sq_le hf p.swap
  simp only [Prod.fst_swap,Prod.snd_swap,fluctPair,fluct,mul_comm (f p.2),mul_comm (maxwell p.2)] at he
  exact he

lemma kick_bound {t θ r y : ℝ} (ht : t ≤ r^2*θ^2) (hr : 0 ≤ r) (ha : θ ∈ front)
    (hy : r*θ/(2*π) ≤ y) : t ≤ 64*y^2 := by
  have hh : 0 ≤ r*θ := mul_nonneg hr ha.1.le
  have hy' : 0 ≤ y := (div_nonneg hh (by positivity)).trans hy
  have he : r*θ ≤ 8*y := by nlinarith [(div_le_iff₀ (by positivity : 0 < 2*π)).mp hy,pi_le_four]
  rw [← mul_pow] at ht
  nlinarith [pow_le_pow_left₀ hh he 2]

theorem Profile.moment_return (h : Profile P) (d : ℕ) (ha : 0 < a) (hη : 0 < η) (hu : η ≤ 2) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ {N : ℕ} {C : ℝ≥0∞} {L R : ℝ} {f : Vel d → ℝ},
    Transfers P d N C L R → 1 ≤ L → 8*L ≤ R → (∀ v, 0 ≤ f v) →
    Pays (momentCost η) P (costSlope a) L R f (expReturn P f C K a η) := by
  obtain ⟨K,hK,hk⟩ := h.transfer_fuel d ha hη hu
  refine ⟨K,hK,?_⟩
  intro N C L R f hw hL hR hf r θ t hr hθ _ ht ht' p hx hx' hy hy'
  have hu := (le_min_iff.mp ht')
  have he := hk f p.1 ‖p.2‖ r t (by linarith) (by linarith) hx (norm_nonneg _) hy' ht hu.1
  have hh := small_thermal p.2 (show costSlope a ≤ 1/2048 from min_le_left _ _) ht
    (kick_bound hu.2 (by linarith) hθ hy)
  have hi := hw.upper _ _ hr hx hx'
  rw [restoration _ (by linarith) (by linarith),cap_top] at hi
  have h₁ := mul_le_mul_of_nonneg_right he (zero_le (devSq f p.2))
  have h₂ := mul_le_mul_of_nonneg_right
    (mul_le_mul hi hh (zero_le _) (zero_le _)) (zero_le (devSq f p.1))
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (opposite_product hf p)
    (zero_le _)) (zero_le _)).trans ?_
  unfold expReturn outer weighted
  convert mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (zero_le 8) using 1 <;> ring

end P23081.V3

