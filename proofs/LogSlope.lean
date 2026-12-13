import Refutation
open Real Set
namespace P23081

theorem logSlope {a b : ℝ} (ha : 0 < a) (hb : a ≤ b) :
    ∃ c ∈ Icc a b, log (b/a) = (b-a) / c := by
  rcases hb.eq_or_lt with h|h
  · subst b
    exact ⟨a,⟨le_rfl,le_rfl⟩,by simp [ha.ne']⟩
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope log (fun x => x⁻¹) h
    (continuousOn_log.mono (fun x hx => (ha.trans_le hx.1).ne'))
    (fun x hx => hasDerivAt_log (ha.trans hx.1).ne')
  refine ⟨c,Ioo_subset_Icc_self hc,?_⟩
  rw [log_div (ha.trans h).ne' ha.ne',div_eq_mul_inv,he]
  have hn := sub_ne_zero.mpr h.ne'
  field_simp

theorem logFactor {A B δ : ℝ} (ha : 1/4 ≤ A) (hb : 1/4 ≤ B)
    (ha' : |A-1| ≤ δ) (hb' : |B-1| ≤ δ) :
    ∃ T : ℝ, 0 < T ∧ T ≤ 4 ∧ |T-1| ≤ 4*δ ∧ 4*diss A B = (B-A)^2*T := by
  obtain ⟨c,hc,he⟩ : ∃ c ∈ Icc (min A B) (max A B), log (B/A) = (B-A)/c := by
    rcases le_total A B with h|h
    · rw [min_eq_left h,max_eq_right h]
      exact logSlope (by linarith) h
    rw [min_eq_right h,max_eq_left h]
    obtain ⟨c,hc,he⟩ := logSlope (by linarith : 0 < B) h
    exact ⟨c,hc,by rw [← inv_div A B,log_inv,he]; ring⟩
  have hq := (le_min ha hb).trans hc.1
  have hp : 0 < c := by linarith
  have hd : |1-c| ≤ δ := by
    rw [abs_le] at ha' hb' ⊢
    have hl := (le_min (show 1-δ ≤ A by linarith) (show 1-δ ≤ B by linarith)).trans hc.1
    have hu := hc.2.trans (max_le (show A ≤ 1+δ by linarith) (show B ≤ 1+δ by linarith))
    constructor <;> linarith
  have hi : c⁻¹ ≤ 4 := by rw [inv_le_iff_one_le_mul₀ hp]; linarith
  refine ⟨c⁻¹,inv_pos.mpr hp,hi,?_,?_⟩
  · rw [show c⁻¹-1 = (1-c)*c⁻¹ by rw [sub_mul,one_mul,mul_inv_cancel₀ hp.ne'],
      abs_mul,abs_of_pos (inv_pos.mpr hp),mul_comm (4:ℝ)]
    exact mul_le_mul hd hi (inv_pos.mpr hp).le ((abs_nonneg _).trans hd)
  · unfold diss
    rw [he,div_eq_mul_inv (B-A)]
    ring

theorem pairClose {a b e H : ℝ} (ha : |a| ≤ H) (hb : |b| ≤ H) (hs : |e| *H ≤ 1/2) :
    1/4 ≤ (1+e*a)*(1+e*b) ∧ |(1+e*a)*(1+e*b)-1| ≤ 5/2*(|e| *H) := by
  have h₁ : |e*a| ≤ |e| *H := by rw [abs_mul]; gcongr
  have h₂ : |e*b| ≤ |e| *H := by rw [abs_mul]; gcongr
  have a' := abs_le.mp (h₁.trans hs)
  have b' := abs_le.mp (h₂.trans hs)
  constructor
  · nlinarith [a'.1,b'.1]
  rw [show (1+e*a)*(1+e*b)-1 = e*a*(1+e*b)+e*b by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul (e*a),abs_of_nonneg (by linarith [b'.1] : 0 ≤ 1+e*b)]
  nlinarith [mul_le_mul_of_nonneg_left b'.2 (abs_nonneg (e*a))]
end P23081
