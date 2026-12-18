import StabilityBudget
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

lemma sqCost_scale {E : Type*} [MeasureSpace E] (a : ℝ) (u : E → ℝ) :
    sqCost (fun x => a * u x) = ENNReal.ofReal (a^2) * sqCost u := by
  rw [sqCost,sqCost,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  simp only [mul_pow,ENNReal.ofReal_mul (sq_nonneg _)]

variable {X : Regime d} {B : ℕ → Kernel} {f : ℕ → Vel d → ℝ} {t : ℕ → ℝ}

lemma CoreBound.tight (h : CoreBound X) (hx : ∀ n, X (B n) (f n))
    (ht : ∀ n, 0 < t n) (he : ∀ n, baseH (f n) = ENNReal.ofReal (t n ^ 2))
    (hd : ∀ n, diss (B n) (f n) ≤ baseH (f n)) :
    Tight2 (fun n => normalized (f n) (t n)) := by
  obtain ⟨C,hC,hc⟩ := h
  apply tight_of_lift (C:=2*C) (by finiteness)
  intro n
  rw [show liftE (normalized (f n) (t n)) = (fun x => (t n)⁻¹ * liftE (localRoot (f n)) x) by
    ext; simp only [liftE,normalized]; ring,sqCost_scale]
  refine (mul_le_mul_of_nonneg_left (hc (hx n)) (zero_le _)).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add (hd n) le_rfl)
    (zero_le C)) (zero_le _)).trans ?_
  rw [he,← two_mul]
  exact (show ENNReal.ofReal ((t n)⁻¹^2) * (C * (2*ENNReal.ofReal (t n^2))) =
    2*C*(ENNReal.ofReal ((t n)⁻¹^2)*ENNReal.ofReal (t n^2)) by ring).trans_le
      (by rw [cancel_normal (ht n),mul_one])

lemma balance_power {s : ℝ} (hs : 0 < s) :
    ENNReal.ofReal (s^3)⁻¹ * (ENNReal.ofReal (s^2)⁻¹ *
      (ENNReal.ofReal ((s^3)^2)+ENNReal.ofReal ((s^3)^2)) +
      ENNReal.ofReal ((((s^2)⁻¹)^2)⁻¹)) = ENNReal.ofReal (3*s) := by
  rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ (s^2)⁻¹),← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp
  ring

def cubert (x : ℝ) := x^((3:ℝ)⁻¹)

lemma cubert_cube {x : ℝ} (hx : 0 ≤ x) : cubert x ^ 3 = x := by
  rw [cubert,← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

end P23081.V3

