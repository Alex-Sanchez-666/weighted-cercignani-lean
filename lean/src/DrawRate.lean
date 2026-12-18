import DrawShortfall
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {s : ℕ} {δ t T e A B θ : ℝ} {h : R3 → ℝ} {f : GasField}
open InformationTheory

def drawConstant : ℝ := 144 * (√(1+excludedCoeff)+1)
lemma drawConstant_pos : 0 < drawConstant := by unfold drawConstant; positivity

lemma draw_small (hd : δ ∈ Ioc 0 1) (hs : (s:ℝ) ≤ |log δ|) :
    (s:ℝ)*δ ≤ 1 ∧ (s:ℝ)^2*√δ ≤ 144*δ^((1:ℝ)/3) := by
  have hp := hd.1
  rw [abs_of_nonpos (log_nonpos hp.le hd.2)] at hs
  have hu := log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [log_inv] at hu
  constructor
  · rw [← le_div_iff₀ hp,one_div]
    linarith
  have hx := log_le_sub_one_of_pos (rpow_pos_of_pos hp (-(1:ℝ)/12))
  rw [log_rpow hp] at hx
  have he : (s:ℝ) ≤ 12*δ^(-(1:ℝ)/12) := by linarith
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) he 2)
    (sqrt_nonneg δ)).trans_eq ?_
  rw [mul_pow,← Real.rpow_mul_natCast hp.le,Real.sqrt_eq_rpow,mul_assoc,← Real.rpow_add hp]
  norm_num

lemma draw_rate (hd : δ ∈ Ioc 0 1) (hs : (s:ℝ) ≤ |log δ|) :
    (s:ℝ)*drawError δ s ≤ drawConstant*δ^((1:ℝ)/3) := by
  obtain ⟨ha,hb⟩ := draw_small hd hs
  have hp := hd.1
  have hc : (s:ℝ)*δ^2 ≤ √δ := by
    have hx : δ ≤ √δ := Real.le_sqrt_of_sq_le (by nlinarith [hd.2])
    nlinarith [mul_le_mul_of_nonneg_right ha hp.le]
  unfold drawError drawConstant
  rw [Real.sqrt_mul' _ hp.le]
  linarith [mul_le_mul_of_nonneg_left hc (sq_nonneg (s:ℝ)),
    mul_le_mul_of_nonneg_right hb (sqrt_nonneg (1+excludedCoeff))]

lemma draw_rate' (hd : δ ∈ Ioc 0 1) (hs : (s:ℝ) ≤ |log δ|) (hl : 1 ≤ s) :
    drawError δ s ≤ drawConstant*δ^((1:ℝ)/3) := by
  exact (le_mul_of_one_le_left (by unfold drawError; positivity) (by exact_mod_cast hl :
    (1:ℝ) ≤ s)).trans (draw_rate hd hs)

end P23081.V3

