import PairTaylor
open MeasureTheory Real Set Filter
namespace P23081

theorem dissLowerSquare {a b L : ℝ} (ha : 0 < a) (hb : 0 < b) (hu : a ≤ L) (hv : b ≤ L) :
    (b-a)^2/(4*L) ≤ diss a b := by
  obtain ⟨c,hc,he⟩ : ∃ c ∈ Icc (min a b) (max a b), log (b/a) = (b-a)/c := by
    rcases le_total a b with h|h
    · rw [min_eq_left h,max_eq_right h]
      exact logSlope ha h
    rw [min_eq_right h,max_eq_left h]
    obtain ⟨c,hc,he⟩ := logSlope hb h
    exact ⟨c,hc,by rw [← inv_div a b,log_inv,he]; ring⟩
  have hp := (lt_min ha hb).trans_le hc.1
  have hq := hc.2.trans (max_le hu hv)
  refine (div_le_div_of_nonneg_left (sq_nonneg (b-a)) (by positivity : 0 < 4*c)
    (mul_le_mul_of_nonneg_left hq (by norm_num))).trans_eq ?_
  rw [diss,he]
  ring

noncomputable def localFree (R : ℝ) := cloudConst*exp (-((1+R)^2+R^2)/2)
theorem localFreePos (R : ℝ) : 0 < localFree R := mul_pos cloudConstPos (exp_pos _)

theorem localFreeBound {x v : R3} {t R : ℝ} (hx : ‖x‖ ≤ 1) (hv : ‖v‖ ≤ R)
    (ht : t ∈ Icc 0 1) : localFree R ≤ freeCloud t x v := by
  rw [localFree,cloudFormula]
  apply mul_le_mul_of_nonneg_left _ cloudConstPos.le
  apply exp_le_exp.mpr
  have hh : ‖x-t • v‖ ≤ 1+R := by
    refine (norm_sub_le _ _).trans (add_le_add hx ?_)
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hv
  unfold cloudY
  linarith [pow_le_pow_left₀ (norm_nonneg _) hh 2,pow_le_pow_left₀ (norm_nonneg _) hv 2]

noncomputable def jumpGap (R d : ℝ) := localFree R ^ 2*d/2
theorem jumpGapPos (R : ℝ) {d : ℝ} (hd : 0 < d) : 0 < jumpGap R d :=
  div_pos (mul_pos (pow_pos (localFreePos R) 2) hd) (by norm_num)

variable {T e A B t R d : ℝ} {h : R3 → ℝ} {f : GasField} {S : Set Phase}
theorem GasRegion.leading (hr : GasRegion h S R d) (ht : t ∈ Icc 0 1)
    {x : R3} (hx : ‖x‖ ≤ 1) {z : Phase} (hz : z ∈ S) :
    2*jumpGap R d ≤ |freeCloud t x z.1.1 * freeCloud t x z.1.2 * inc h z| := by
  obtain ⟨hu,_,hi⟩ := hr.bounds z hz
  rw [abs_mul,abs_of_pos (mul_pos (freePositive _ _ _) (freePositive _ _ _))]
  have hv := localFreeBound hx ((norm_fst_le z.1).trans hu) ht
  have hw := localFreeBound hx ((norm_snd_le z.1).trans hu) ht
  have hp := localFreePos R
  have hf := mul_le_mul hv hw hp.le (freePositive _ _ _).le
  refine le_trans (le_of_eq ?_) (mul_le_mul hf hi hr.gap.le
    (mul_pos (freePositive _ _ _) (freePositive _ _ _)).le)
  unfold jumpGap
  ring

theorem CloudWindow.jumpLower (hw : CloudWindow h T e A B f) (hr : GasRegion h S R d)
    (he : 0 < e) (ha : 0 < A) (hb : 0 < B) (ht : t ∈ Icc 0 T)
    (hs : 2*pairError A B T e ≤ jumpGap R d)
    {x : R3} (hx : ‖x‖ ≤ 1) {z : Phase} (hz : z ∈ S) :
    jumpGap R d*e ≤ |f t x (z.1.1+jump z)*f t x (z.1.2-jump z)-f t x z.1.1*f t x z.1.2| := by
  have hu := hr.leading (t := t) ⟨ht.1,by linarith [ht.2,hw.time.small]⟩ hx hz
  have hv := (hw.jumpTaylor he ha hb ht x z).trans hs
  rw [abs_sub_comm] at hv
  have hh := (abs_sub_abs_le_abs_sub _ _).trans hv
  rw [abs_div,abs_of_pos he] at hh
  apply (le_div_iff₀ he).mp
  linarith
end P23081
