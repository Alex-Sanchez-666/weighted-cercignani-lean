import InsertionChance
open MeasureTheory Real Set Filter
namespace P23081

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {b r : X → ℝ} {k : ℝ}
theorem thinnedInformation (hb : ∀ x, 0 < b x) (hm : Measurable b) (hi : Integrable b μ)
    (hu : (∫ x, b x ∂μ) = 1) (hr : Measurable r) (hk : k ≤ 1/2)
    (hs : ∀ x, r x ∈ Icc (1-k) 1) :
    let p := fun x => b x*r x
    let m := ∫ x, p x ∂μ
    let P := densityLaw μ (fun x => p x/m)
    let Q := densityLaw μ b
    Integrable p μ ∧ m ∈ Icc (1-k) 1 ∧ IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧
    P ≪ Q ∧ Integrable (logRN P Q) P ∧ infoIntegral P Q ≤ 2*k^2 := by
  let p := fun x => b x*r x
  let m := ∫ x, p x ∂μ
  have hl (x : X) : 0 < r x := by linarith [(hs x).1]
  have hp (x : X) : 0 < p x := mul_pos (hb x) (hl x)
  have hq (x : X) : p x ≤ b x := mul_le_of_le_one_right (hb x).le (hs x).2
  have hj : Integrable p μ := hi.mono' (hm.mul hr).aestronglyMeasurable
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs,abs_of_pos (hp x)]; exact hq x)
  have hx : m ∈ Icc (1-k) 1 := by
    refine ⟨?_,(integral_mono hj hi hq).trans_eq hu⟩
    have he := integral_mono (hi.mul_const (1-k)) hj
      (fun x => mul_le_mul_of_nonneg_left (hs x).1 (hb x).le)
    rwa [integral_mul_const,hu,one_mul] at he
  have hz : 1/2 ≤ m := by linarith [hx.1]
  have hpos : 0 < m := by linarith
  have hv (x : X) : ‖entropyGap (p x) (b x)‖ ≤ b x*k^2 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (gapNonneg (hp x).le (hb x))]
    refine (entropySandwich (hp x) (hb x)).2.trans ?_
    have hh : |r x-1| ≤ k := by
      rw [abs_of_nonpos (sub_nonpos.mpr (hs x).2)]
      linarith [(hs x).1]
    have he := pow_le_pow_left₀ (abs_nonneg _) hh 2
    rw [sq_abs] at he
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left he (hb x).le)
    have := hb x
    unfold p
    field_simp
  have hpm : Measurable p := hm.mul hr
  have hg : Integrable (fun x => entropyGap (p x) (b x)) μ :=
    (hi.mul_const (k^2)).mono' (((hpm.mul (hpm.div hm).log).sub (hpm.sub hm)).aestronglyMeasurable)
      (Eventually.of_forall hv)
  have ht := normalizedLogIntegral (fun x => (hp x).le) hb hj hi hpos rfl hu hg
  have hn (x : X) := (div_pos (hp x) hpos).le
  haveI := densityProbability (fun x => (hb x).le) hi hu
  have hd := densityInformation hn hb (hpm.div_const m) hm ht.1
  refine ⟨hj,hx,densityProbability hn (hj.div_const m) (by rw [integral_div]; exact div_self hpos.ne'),
    inferInstanceAs (IsProbabilityMeasure (densityLaw μ b)),hd.1,hd.2.1,hd.2.2.trans_le (ht.2.trans ?_)⟩
  apply (div_le_iff₀ hpos).mpr
  have he := norm_integral_le_of_norm_le (hi.mul_const (k^2)) (Eventually.of_forall hv)
  rw [Real.norm_eq_abs,integral_mul_const,hu,one_mul] at he
  linarith [le_abs_self (∫ x, entropyGap (p x) (b x) ∂μ),mul_le_mul_of_nonneg_left hz (sq_nonneg k)]
end P23081
