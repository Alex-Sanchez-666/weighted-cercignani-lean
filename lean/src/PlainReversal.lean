import EnergyTight
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

def plain (P : ℝ → ℝ) (f : Vel d → ℝ) (R : ℝ) :=
  tailFn (R/8) (fun v => wt P ‖v‖ * dens f v)
def plainIn (P : ℝ → ℝ) (f : Vel d → ℝ) (C : ℝ≥0∞) (L R : ℝ) (p : Phase d) :=
  ENNReal.ofReal (L^2)*C * outer (plain P f R) (dens f) p
def plainOut (P : ℝ → ℝ) (f : Vel d → ℝ) (C : ℝ≥0∞) (R : ℝ) (p : Phase d) :=
  C * outer (plain P f R) (thermal f) p

variable {P : ℝ → ℝ} {f : Vel d → ℝ} {r L R : ℝ} {C : ℝ≥0∞} {b : Kernel}

lemma uncentered_jump {x y c t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hc : 0 < c) (ht : 0 ≤ t) :
    ENNReal.ofReal (t*x) ≤ ENNReal.ofReal (2/c) * jump x y +
      ENNReal.ofReal (surcharge c t) * ENNReal.ofReal y := by
  rcases hx.eq_or_lt with h|h
  · simp [← h]
  rcases le_total (exp (1+c*t)*y) x with he|he
  · exact le_add_right (jump_large h hy hc ht he)
  apply le_add_left
  rw [← ENNReal.ofReal_mul (by unfold surcharge; positivity),surcharge,mul_assoc]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left he ht)

@[fun_prop] theorem plain_meas (h : Profile P) (hf : Measurable f) (R : ℝ) :
    Measurable (plain P f R) := tailFn_meas _
      ((h.wt_meas.comp measurable_norm).mul (dens_meas hf))

lemma plain_le {p : Phase d} {N : ℕ} (h : Transfers P d N C L R) (hL : 1 ≤ L)
    (hR : 8*L ≤ R) (hr : R/2 < r) (h₁ : r/4 ≤ ‖p.1‖) (h₂ : ‖p.1‖ ≤ 2*r) (f : Vel d → ℝ) :
    ENNReal.ofReal (P r) * dens f p.1 ≤ C * plain P f R p.1 := by
  have ha := h.upper _ _ hr h₁ h₂
  rw [restoration _ (by linarith) (by linarith),cap_top] at ha
  have hp : p.1 ∈ {x | R/8 < ‖x‖} := by change R/8 < ‖p.1‖; linarith
  simp only [plain,tailFn,indicator_of_mem hp,← mul_assoc]
  exact mul_le_mul_of_nonneg_right ha (zero_le _)

lemma plain_in {p : Phase d} {θ : ℝ} {N : ℕ} (h : Transfers P d N C L R) (hL : 1 ≤ L)
    (hR : 8*L ≤ R) (hr : R/2 < r) (h₁ : r/4 ≤ ‖p.1‖) (h₂ : ‖p.1‖ ≤ 2*r)
    (hp : active f R (fun _ => 1) p) (hb : r*θ < L) (hz : 0 ≤ r*θ)
    (ht : logCost r θ ≤ r^2*θ^2) :
    ENNReal.ofReal (P r) * (ENNReal.ofReal (logCost r θ) * burnt f R (fun _ => 1) p) ≤
      ENNReal.ofReal (unitCost r θ) * plainIn P f C L R p := by
  have hi := ENNReal.ofReal_le_ofReal (small_angle hL hb hz ht)
  rw [ENNReal.ofReal_mul (by unfold unitCost; positivity)] at hi
  rw [hp.val,ENNReal.ofReal_one,one_mul,plainIn,outer]
  convert mul_le_mul_of_nonneg_right (mul_le_mul hi
    (plain_le h hL hR hr h₁ h₂ f) (zero_le _) (zero_le _)) (zero_le (dens f p.2)) using 1 <;> ring

lemma plain_out {p : Phase d} {θ : ℝ} {N : ℕ} (h : Transfers P d N C L R) (hL : 1 ≤ L)
    (hR : 8*L ≤ R) (hr : R/2 < r) (h₁ : r/4 ≤ ‖p.1‖) (h₂ : ‖p.1‖ ≤ 2*r)
    (ha : θ ∈ front) (hb : L ≤ r*θ) (hy : r*θ/(2*π) ≤ ‖p.2‖)
    (hf : ∀ v, 0 ≤ f v) :
    ENNReal.ofReal (P r) * (ENNReal.ofReal (surcharge smallFactor (logCost r θ))
      * ENNReal.ofReal (f p.1 * f p.2)) ≤ plainOut P f C R p := by
  have ht := (log_charge d (fun _ _ => 0)).pos (θ:=θ) (by linarith : 0 < r)
  have hi := log_covered f L r θ _ (by linarith) ha hb ht le_rfl p.2 hy
  rw [ENNReal.ofReal_mul (hf _),plainOut,outer]
  convert mul_le_mul (plain_le h hL hR hr h₁ h₂ f) hi (zero_le _) (zero_le _) using 1 <;>
    simp only [dens,mul_assoc]
  all_goals ring

end P23081.V3

