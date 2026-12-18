import EnergeticSupply
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {p h e τ a t R H₀ S δ : ℝ}

lemma heat_temperature (hd : 0 < (d:ℝ)) (hp : 0 ≤ p) (hb : p*d ≤ h)
    (hh : h ≤ d/2) :
    ∃ t : ℝ, 1 ≤ t ∧ t ≤ 2 ∧ (1-p)*(d/t^2)+h = d ∧ d*log t ≤ 2*h := by
  have hc : 0 < 1-p := by
    apply sub_pos.mpr
    exact lt_of_mul_lt_mul_right (by linarith : p*d < 1*d) hd.le
  have hv : 0 < d-h := by linarith
  let t := √((1-p)*d / (d-h))
  have hi : 1 ≤ (1-p)*d / (d-h) := by rw [le_div_iff₀ hv]; linarith
  have ht : 1 ≤ t := by simpa [t] using Real.sqrt_le_sqrt hi
  have he : t^2 = (1-p)*d / (d-h) := Real.sq_sqrt (zero_le_one.trans hi)
  have hm : t^2*(d-h) = (1-p)*d := (eq_div_iff hv.ne').mp he
  have hu : t^2 ≤ 2 := by
    rw [he,div_le_iff₀ hv]; nlinarith
  refine ⟨t,ht,by nlinarith,?_,?_⟩
  · rw [he]; field_simp; ring
  have hl : log t ≤ t^2-1 := by
    apply (log_le_sub_one_of_pos (zero_lt_one.trans_le ht)).trans
    nlinarith
  have hh' := (mul_nonneg hp hd.le).trans hb
  linarith only [hm,mul_nonneg hp hd.le,mul_le_mul_of_nonneg_left hl hd.le,
    mul_le_mul_of_nonneg_right hu hh']

lemma low_heat (hd : 0 < (d:ℝ)) (he : (d:ℝ) ≤ e) (hs : 0 ≤ S) (h₀ : 0 < H₀) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {τ a R : ℝ}, 0 ≤ τ → τ ≤ δ → 0 < a → 1 ≤ R → a*R^2 ≤ δ →
      ∃ t : ℝ, Balanced d e R τ a t ∧ d*log t + S*portion τ a + heat e R τ a ≤ H₀ := by
  have hx := hd.trans_le he
  let δ := min (d/2/(3*e+2)) (H₀/(3*S+3*(3*e+2)))
  have hδ : 0 < δ := by unfold δ; positivity
  refine ⟨δ,hδ,?_⟩
  intro τ a R hτ hτ' ha hR ha'
  have hi : δ*(3*e+2) ≤ d/2 := (le_div_iff₀ (by positivity)).mp (min_le_left _ _)
  have hj : δ*(3*S+3*(3*e+2)) ≤ H₀ := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hp : 0 ≤ portion τ a := by unfold portion; positivity
  have hm : portion τ a ≤ 3*δ := by
    unfold portion
    linarith [le_mul_of_one_le_right ha.le (one_le_pow₀ hR (n:=2))]
  have ht : heat e R τ a ≤ δ*(3*e+2) := by
    unfold heat; linarith [mul_le_mul_of_nonneg_right hm hx.le]
  have hb : portion τ a*d ≤ heat e R τ a :=
    (mul_le_mul_of_nonneg_left he hp).trans (le_add_of_nonneg_right (by positivity))
  obtain ⟨t,hl,hu,h,hlog⟩ := heat_temperature hd hp hb (ht.trans hi)
  have hc : portion τ a < 1 := lt_of_mul_lt_mul_right
    (by linarith : portion τ a*d < 1*d) hd.le
  exact ⟨t,⟨hR,hτ,ha,hc,hl,hu,h⟩,by linarith [mul_le_mul_of_nonneg_left hm hs]⟩

end P23081.V3

