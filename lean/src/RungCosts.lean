import RungBounds
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {P W : ℝ → ℝ} {g T : Vel d → ℝ} {R D t : ℝ}

lemma Located.bill (h : Located R T) (hr : 1 ≤ R)
    (_hp : Profile P) (hc : dyad P D)
    (ht : ∀ v, 0 ≤ T v) (hi : Integrable (fun x => maxwell x * T x)) :
    totalToll P T ≤ ENNReal.ofReal (D*P R) * ENNReal.ofReal (∫ x, maxwell x * T x) := by
  rw [ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall fun x => mul_nonneg (maxwell_pos _).le (ht x)),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono; intro x; dsimp only
  by_cases he : T x = 0
  · simp [he]
  obtain ⟨ha,hb⟩ := h x he
  apply mul_le_mul_of_nonneg_right _ (zero_le _)
  rw [wt,max_eq_right (hr.trans ha)]
  exact ENNReal.ofReal_le_ofReal (hc _ _ (hr.trans ha) hr hb (by linarith))

lemma Located.entropy (h : Located R g) (hr : 1 ≤ R) (hw : Radial W)
    (hd : 1 ≤ D) (hc : dyad W D) (hi : Integrable (fun x => maxwell x * g x^2))
    (hb : ∀ v, shiftRatio g t v ∈ Icc (1/2:ℝ) 2) :
    ENNReal.ofReal (W R*t^2) * ENNReal.ofReal (∫ x, maxwell x * g x^2) ≤
      ENNReal.ofReal (9*D) * V3.entropy W (tiltM (shiftRatio g t)) := by
  rw [ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall fun x => mul_nonneg (maxwell_pos _).le (sq_nonneg _)),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,V3.entropy,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono; intro x; dsimp only
  by_cases he : g x = 0
  · simp [he]
  obtain ⟨ha,hc'⟩ := h x he
  have hu := hc _ _ hr (hr.trans ha) (by linarith) hc'
  have hp := hw.positive _ (norm_nonneg x)
  have ht := hw.pos R hr
  have hm := maxwell_pos x
  have hf := ratio_floor (hb x)
  rw [show shiftRatio g t x-1 = t*g x by simp [shiftRatio],mul_pow] at hf
  rw [tiltM,mul_div_cancel_left₀ _ hm.ne',
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ W R*t^2),
    ← ENNReal.ofReal_mul (by linarith : 0 ≤ 9*D)]
  apply ENNReal.ofReal_le_ofReal
  have := zero_lt_one.trans_le hd
  linarith only [mul_le_mul_of_nonneg_right hu (show 0 ≤ t^2*(maxwell x*g x^2) by positivity),
    mul_le_mul_of_nonneg_left hf (show 0 ≤ D*W ‖x‖*maxwell x by positivity)]

end P23081.V3

