import GrazingWindow
open MeasureTheory Real Set Filter
namespace P23081
variable {g : R3 → ℝ} {x y : R3}
open scoped Classical NNReal ContDiff
variable {K : Kernel} {k R H D ν r t : ℝ} {w : ℝ → ℝ}

theorem TailWindow.jumpBounds (h : TailWindow K k H R D w) :
    ∀ᵐ z ∂windowMeasure K k R w, H ≤ ‖jump z‖ ∧ ‖jump z‖ ≤ ‖relVel z.1‖/2 := by
  filter_upwards [h.regular] with z hz
  let r := ‖relVel z.1‖
  let t := z.2.1
  have hr : R ≤ r := hz.1
  have hp : 0 < r := zero_lt_one.trans_le (h.radius.trans hr)
  have he : w r < t := hz.2.1
  have hw := h.width r hr
  have ht : t ≤ 1 := by linarith [show t ≤ 2*w r from hz.2.2,hw.2]
  have ht0 : 0 ≤ t/2 := by linarith [hw.1]
  have ht1 : t/2 ≤ π/2 := by
    linarith [sin_pi_div_two,sin_le (by positivity : (0:ℝ) ≤ π/2)]
  have hl := mul_le_sin ht0 ht1
  have hs := sin_nonneg_of_nonneg_of_le_pi ht0 (by linarith [pi_pos])
  have hj : ‖jump z‖ = r*sin (t/2) := by
    apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg hp.le hs)).mp
    rw [mul_pow]
    exact shift_sq _ _ _
  rw [hj]
  constructor
  · have hi : w r/π ≤ sin (t/2) := by
      refine le_trans ?_ hl
      rw [div_mul_eq_mul_div]
      gcongr
      linarith
    have hh := mul_le_mul_of_nonneg_left hi hp.le
    rw [← mul_div_assoc] at hh
    exact ((le_div_iff₀ pi_pos).mpr (h.shift r hr)).trans hh
  exact (mul_le_mul_of_nonneg_left ((sin_le ht0).trans (by linarith : t/2 ≤ 1/2)) hp.le).trans_eq
    (by ring)

theorem TailWindow.outputs (h : TailWindow K k H R D w) :
    ∀ᵐ z ∂windowMeasure K k R w, ‖z.1.2‖ ≤ 1 →
      H-1 ≤ ‖(pairMap z).2.1‖ ∧ H-1 ≤ ‖(pairMap z).2.2‖ := by
  filter_upwards [h.jumpBounds] with z hz
  intro hy
  change H-1 ≤ ‖z.1.1+jump z‖ ∧ H-1 ≤ ‖z.1.2-jump z‖
  unfold relVel at hz
  have hh := norm_sub_le z.1.1 z.1.2
  have hi := norm_sub_le (z.1.1+jump z) (jump z)
  rw [add_sub_cancel_right] at hi
  have hj := norm_sub_le z.1.2 (z.1.2-jump z)
  rw [sub_sub_cancel] at hj
  constructor <;> linarith [hz.1,hz.2]
end P23081
