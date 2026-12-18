import SmallCharge
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {b q : Kernel} {f g : Vel d → ℝ} {c R L γ : ℝ} {C : ℝ≥0∞} {N : ℕ}
    {B : Vel d → ℝ≥0∞}

def Covered (q : Kernel) (c L : ℝ) (f : Vel d → ℝ) (B : Vel d → ℝ≥0∞) :=
  ∀ r θ t : ℝ, 1 ≤ r → θ ∈ front → L ≤ r*θ → 0 ≤ t → t ≤ q r θ →
    ∀ y : Vel d, r*θ/(2*π) ≤ ‖y‖ → ENNReal.ofReal (surcharge c t) * dens f y ≤ B y

lemma active_jump (hf : ∀ v, 0 ≤ f v)
    (v : Vel d) (r : Radius) (k σ : Dir d)
    (hc : 0 < c)
    {t : ℝ} (ht : 0 ≤ t)
    (hs : 4 * exp (1+c*t) *
       (maxwell (state v r.val k).1 * maxwell (state v r.val k).2) ≤
       f (state v r.val k).1 * f (state v r.val k).2) :
    ENNReal.ofReal (t*(f (state v r.val k).1 * f (state v r.val k).2)) ≤
    ENNReal.ofReal (2/c) * changeLog f (state v r.val k,state v r.val σ) +
    ENNReal.ofReal (surcharge c t) * 4 * ENNReal.ofReal ((fluctPair f (state v r.val σ))^2) := by

  let p := state v r.val k
  have he : maxwell (state v r.val σ).1 * maxwell (state v r.val σ).2 =
      maxwell p.1 * maxwell p.2 := by
    have hw := maxwell_product p.1 p.2 σ.val (unit_dir σ)
    change maxwell (after (state v r.val k) σ).1 * maxwell (after (state v r.val k) σ).2 = _ at hw
    rw [after_state] at hw
    exact hw
  have hm := mul_pos (maxwell_pos p.1) (maxwell_pos p.2)
  have hx : 0 < f p.1 * f p.2 := lt_of_lt_of_le (by
    change 0 < 4 * exp (1+c*t) * (maxwell p.1*maxwell p.2)
    exact mul_pos (by positivity) hm) hs
  simp only [fluctPair,fluct,he,changeLog]
  exact centered_jump hx (mul_nonneg (hf _) (hf _)) hm.le hc ht hs

lemma refund {A X U Z : ℝ≥0∞} (ha : A ≠ 0) (ha' : A ≠ ⊤) (h : A*X ≤ U*Z) :
    X ≤ U*(A⁻¹*Z) := by
  have hh := mul_le_mul_of_nonneg_left h (zero_le A⁻¹)
  rw [← mul_assoc,ENNReal.inv_mul_cancel ha ha',one_mul,mul_left_comm] at hh
  exact hh

lemma kick_sq {x r θ : ℝ} (hr : 0 ≤ r) (ht : θ ∈ front) (hx : r/4 ≤ x) :
    r^2*θ^2 ≤ 64*x^2 := by
  have he : θ ≤ 2 := by linarith [ht.2,Real.pi_le_four]
  have ht' : 0 ≤ r*θ := mul_nonneg hr ht.1.le
  rw [← mul_pow]
  nlinarith [pow_le_pow_left₀ ht' (show r*θ ≤ 8*x by nlinarith) 2]

end P23081.V3

