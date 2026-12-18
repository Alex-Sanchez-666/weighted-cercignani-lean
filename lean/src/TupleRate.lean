import TupleTruncation
open MeasureTheory Real Set Filter
namespace P23081
noncomputable def tupleCut (B δ : ℝ) := 16*(1+log B)*(1+|log δ|)
noncomputable def tupleRate (B D : ℝ) := 64*(1+log B)*D+64

variable {δ θ B D : ℝ} {s : ℕ}
theorem tupleCutPos (hB : 1 ≤ B) (δ : ℝ) : 0 < tupleCut B δ := by
  have := log_nonneg hB
  unfold tupleCut
  positivity

theorem tupleTailRate (hB : 1 ≤ B) (hd : δ ∈ Ioc 0 1) (hq : θ ∈ Ioc 0 1)
    (hs : (s:ℝ) ≤ |log δ|) :
    exp (-tupleCut B δ/16)*B^s ≤ δ^θ := by
  have hb := zero_lt_one.trans_le hB
  have hl := log_nonneg hB
  have hu := log_nonpos hd.1.le hd.2
  rw [← exp_log (pow_pos hb s),log_pow,← exp_add,Real.rpow_def_of_pos hd.1]
  apply exp_le_exp.mpr
  unfold tupleCut
  rw [abs_of_nonpos hu] at hs ⊢
  linarith [mul_le_mul_of_nonneg_right hs hl,mul_le_mul_of_nonpos_left hq.2 hu]

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p b W H : X → ℝ}

theorem WeightedSample.rate (h : WeightedSample μ p b W)
    (hh : Integrable H μ) (hb : ∀ x, exp (W x/32)*(W x/2)*b x ≤ H x)
    (hB : 1 ≤ B) (hm : (∫ x, H x ∂μ) ≤ 16*B^s)
    (hd : δ ∈ Ioc 0 1) (hq : θ ∈ Ioc 0 1) (hs : (s:ℝ) ≤ |log δ|)
    (he : (∫ x, |p x-b x| ∂μ) ≤ D*δ^θ) :
    (∫ x, W x*|p x-b x| ∂μ) ≤ tupleRate B D*bridgeScale δ θ := by
  have hk := tupleCutPos hB δ
  refine (h.truncate hh hb hk.le).trans ?_
  refine (add_le_add (mul_le_mul_of_nonneg_left he (show 0 ≤ 4*tupleCut B δ by positivity))
    (mul_le_mul_of_nonneg_left hm (show 0 ≤ 4*exp (-tupleCut B δ/16) by positivity))).trans ?_
  have hn := mul_nonneg (rpow_pos_of_pos hd.1 θ).le (abs_nonneg (log δ))
  have hf := tupleTailRate hB hd hq hs
  have hu : 4*tupleCut B δ*(D*δ^θ) = 64*(1+log B)*D*bridgeScale δ θ := by
    unfold tupleCut bridgeScale; ring
  rw [hu,tupleRate,add_mul]
  apply add_le_add le_rfl
  unfold bridgeScale
  linarith

theorem WeightedSample.normalizedRate (h : WeightedSample μ p b W)
    (hh : Integrable H μ) (hb : ∀ x, exp (W x/32)*(W x/2)*b x ≤ H x)
    (hB : 1 ≤ B) (hm : (∫ x, H x ∂μ) ≤ 16*B^s)
    (hd : δ ∈ Ioc 0 1) (hq : θ ∈ Ioc 0 1) (hs : (s:ℝ) ≤ |log δ|)
    (he : (∫ x, |p x-b x| ∂μ) ≤ D*δ^θ) (hsmall : D*δ^θ ≤ 1/2)
    {C : ℝ} (hc : 1 ≤ C) (hl : ∀ᵐ x ∂μ, b x < p x → log (p x/b x) ≤ C*W x) :
    let m := ∫ x, p x ∂μ
    0 < m ∧ Integrable (fun x => p x/m*log (p x/m/b x)) μ ∧
    (∫ x, p x/m*log (p x/m/b x) ∂μ) ≤ 2*C*tupleRate B D*bridgeScale δ θ := by
  have hu := h.massLower (he.trans hsmall)
  have hp : 0 < ∫ x, p x ∂μ := by linarith
  have hg := h.gap hc hl
  have hi := normalizedLogIntegral h.pnonneg h.bpos h.pInt h.bInt hp rfl h.bMass hg.1
  refine ⟨hp,hi.1,hi.2.trans ?_⟩
  have hn : 0 ≤ ∫ x, entropyGap (p x) (b x) ∂μ := integral_nonneg (μ := μ) fun x => gapNonneg (h.pnonneg x) (h.bpos x)
  have hx := hg.2.trans (mul_le_mul_of_nonneg_left (h.rate hh hb hB hm hd hq hs he)
    (zero_le_one.trans hc))
  exact (div_le_div_of_nonneg_left hn (by norm_num : (0:ℝ)<1/2) hu).trans (by linarith)
end P23081
