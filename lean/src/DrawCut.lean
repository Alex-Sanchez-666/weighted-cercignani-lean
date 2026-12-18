import DrawClose
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {s : ℕ} {δ t T e A B θ : ℝ} {h : R3 → ℝ} {f : GasField}
open InformationTheory

variable {p u : GasTuple s → ℝ}

lemma DrawData.truncate (a : DrawData f t δ θ p u)
    (hw : CloudWindow h T e A B f) (ht : t ∈ Icc 0 T)
    {H : GasTuple s → ℝ} (hh : Integrable H)
    (hb : ∀ x, exp (tupleWeight t x/32)*(tupleWeight t x/2)*tupleDensity f t x ≤ H x)
    {K : ℝ} (hk : 0 ≤ K) :
    (∫ x, tupleWeight t x*|u x-tupleDensity f t x|) ≤
      (∫ x, tupleWeight t x*u x)-(∫ x : GasTuple s, tupleWeight t x*tupleDensity f t x) +
      4*K*(∫ x, |u x-tupleDensity f t x|)+4*exp (-K/16)*(∫ x, H x) := by
  have hu := (a.int.sub (hw.tupleInt ht s)).abs
  have hv := (a.weight.sub (hw.tupleMoment ht s)).add (hu.const_mul (4*K))
  have hi := hv.add (hh.const_mul (4*exp (-K/16)))
  have hn (x : GasTuple s) := (Nat.cast_nonneg _).trans (tupleWeightLower x t)
  refine (integral_mono_of_nonneg (Eventually.of_forall fun x =>
    mul_nonneg (hn x) (abs_nonneg (u x-tupleDensity f t x))) hi ?_).trans ?_
  · filter_upwards with x
    have he := weightedTruncation (m := H x) (div_nonneg (hn x) (by norm_num : (0:ℝ) ≤ 2))
      (a.nonneg x) (hw.tuplePositive ht x).le hk
      (by rw [show tupleWeight t x/2/16 = tupleWeight t x/32 by ring]; exact hb x)
    simp only [Pi.add_apply,Pi.sub_apply]
    linarith
  rw [integral_add' hv (hh.const_mul _),integral_add' (a.weight.sub (hw.tupleMoment ht s)) (hu.const_mul _),
    integral_sub' a.weight (hw.tupleMoment ht s),integral_const_mul,integral_const_mul]
  exact le_rfl

lemma DrawData.weighted (a : DrawData f t δ θ p u)
    (hw : CloudWindow h T e A B f) (hp : GasProfile h) (ht : t ∈ Icc 0 T)
    (hd : δ ∈ Ioc 0 1) (hq : θ ∈ Ioc 0 1) (hs : 1 ≤ s) (hu : (s:ℝ) ≤ |log δ|) :
    (∫ x, tupleWeight t x*|u x-tupleDensity f t x|) ≤
      (drawMoment+tupleRate tupleBase drawMult)*bridgeScale δ (drawEx θ) := by
  let K := tupleCut tupleBase δ
  have hk : 0 < K := tupleCutPos tupleBaseOne δ
  refine (a.truncate hw ht (tupleMajorInt s t).1 (hw.tupleTailWeighted ht) hk.le).trans ?_
  refine (add_le_add (add_le_add (a.extra hw hp ht hd hq hu)
    (mul_le_mul_of_nonneg_left (a.L1 hw ht hd hs hu) (show 0 ≤ 4*K by positivity)))
    (mul_le_mul_of_nonneg_left (tupleMajorInt s t).2
      (show 0 ≤ 4*exp (-K/16) by positivity))).trans ?_
  have hn := mul_nonneg (rpow_pos_of_pos hd.1 (drawEx θ)).le (abs_nonneg (log δ))
  have hf := tupleTailRate tupleBaseOne hd (drawEx_range hq) hu
  change exp (-K/16)*tupleBase^s ≤ _ at hf
  have he : 4*K*(drawMult*δ^(drawEx θ)) =
      64*(1+log tupleBase)*drawMult*bridgeScale δ (drawEx θ) := by
    unfold K tupleCut bridgeScale; ring
  rw [he,tupleRate]
  unfold bridgeScale
  linarith

end P23081.V3

