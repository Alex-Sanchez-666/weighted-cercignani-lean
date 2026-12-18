import ProfileFloor
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

def polyField (k : ℕ) (v : Vel d) := ENNReal.ofReal ((max 1 ‖v‖)^k)
def energyError (f : Vel d → ℝ) (v : Vel d) := ENNReal.ofReal (weight2 v) * devSq f v

def MomentSplit (X : Regime d) :=
  ∀ k : ℕ, ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {B f}, X B f →
    ∃ S : Set (Vel d), MeasurableSet S ∧
      (∫⁻ x in S, energyError f x) ≤ C * scaleH B f ∧
      (∫⁻ x in Sᶜ, polyField k x * devSq f x) ≤ C

lemma weight2_max (x : Vel d) : weight2 x ≤ 2*(max 1 ‖x‖)^2 := by
  rw [two_mul,weight2]
  exact add_le_add (one_le_pow₀ (le_max_left _ _)) (by gcongr; exact le_max_right _ _)

lemma cubic_floor {P : ℝ → ℝ} (h : Profile P) :
    ∃ k : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ x : Vel d,
      weight2 x ^ 3 ≤ C * (max 1 ‖x‖)^k * (P (max 1 ‖x‖))^2 := by
  obtain ⟨n,A,hA,ha⟩ := h.floor_bound
  refine ⟨2*3+n*2,2^3*A^2,by positivity,fun x => ?_⟩
  have hu := pow_le_pow_left₀ (weight2_pos x).le (weight2_max x) 3
  have hv := one_le_pow₀ (ha ‖x‖) (n:=2)
  refine (hu.trans (le_mul_of_one_le_right (by positivity) hv)).trans_eq ?_
  rw [pow_add, pow_mul,pow_mul]
  ring

lemma Profile.interpolate {P : ℝ → ℝ} (h : Profile P) :
    ∃ k : ℕ, ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ L : ℝ, 1 ≤ L → ∀ (f : Vel d → ℝ) x,
      energyError f x ≤ ENNReal.ofReal L * weighted f (wt P) x +
        (ENNReal.ofReal ((L^2)⁻¹)*C) * (polyField k x * devSq f x) := by
  obtain ⟨k,C,hC,hc⟩ := cubic_floor (d:=d) h
  refine ⟨k,ENNReal.ofReal C,ENNReal.ofReal_ne_top,fun L hL f x => ?_⟩
  have hL' : 0 < L := by linarith
  have hp := h.pos _ (le_max_left 1 ‖x‖)
  by_cases he : weight2 x ≤ L * P (max 1 ‖x‖)
  · apply le_add_right
    rw [energyError,weighted,wt,← mul_assoc,← ENNReal.ofReal_mul hL'.le]
    exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal he) (zero_le _)
  apply le_add_left
  have hu := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_pos hL' hp).le (le_of_not_ge he) 2)
    (weight2_pos x).le
  rw [mul_pow,← pow_succ',← mul_assoc] at hu
  have hh := le_of_mul_le_mul_right (hu.trans (hc x)) (pow_pos hp 2)
  rw [energyError,polyField,← mul_assoc,← ENNReal.ofReal_mul (by positivity : 0 ≤ (L^2)⁻¹),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ (L^2)⁻¹*C)]
  apply mul_le_mul_of_nonneg_right _ (zero_le _)
  apply ENNReal.ofReal_le_ofReal
  rw [mul_assoc, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
  exact hh

end P23081.V3

