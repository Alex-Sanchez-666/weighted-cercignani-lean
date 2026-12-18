import DrawLog
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {s : ℕ} {δ t T e A B θ : ℝ} {h : R3 → ℝ} {f : GasField}
open InformationTheory

variable {p u : GasTuple s → ℝ}

lemma DrawData.gap (a : DrawData f t δ θ p u)
    (hw : CloudWindow h T e A B f) (hp : GasProfile h) (ht : t ∈ Icc 0 T)
    (hd : δ ∈ Ioc 0 1) (hq : θ ∈ Ioc 0 1) (hs : 1 ≤ s) (hu : (s:ℝ) ≤ |log δ|) :
    Integrable (fun x => entropyGap (u x) (tupleDensity f t x)) ∧
    (∫ x, entropyGap (u x) (tupleDensity f t x)) ≤ drawKLRate/2*bridgeScale δ (drawEx θ) := by
  have hj : Integrable (fun x => tupleWeight t x*|u x-tupleDensity f t x|) := by
    apply (a.weight.sub (hw.tupleMoment ht s)).abs.congr
    filter_upwards with x
    change |tupleWeight t x*u x-tupleWeight t x*tupleDensity f t x| = _
    rw [← mul_sub,abs_mul,abs_of_nonneg ((Nat.cast_nonneg _).trans (tupleWeightLower x t))]
  have h1 := hj.const_mul drawSlope
  have h2 := (a.int.sub a.pp).abs.const_mul (4*s*|log δ|)
  have hm : Measurable (fun x => entropyGap (u x) (tupleDensity f t x)) :=
    (a.meas.mul (a.meas.div (hw.tupleMeas s t)).log).sub (a.meas.sub (hw.tupleMeas s t))
  have hle : ∀ᵐ x, entropyGap (u x) (tupleDensity f t x) ≤
      drawSlope*(tupleWeight t x*|u x-tupleDensity f t x|)+4*s*|log δ| * |u x-p x| := by
    filter_upwards [a.cap,a.upper] with x hcap htop
    exact draw_gap hw ht hd hs x (a.nonneg x) hcap htop
  have hi : Integrable (fun x => entropyGap (u x) (tupleDensity f t x)) := by
    refine (h1.add h2).mono' hm.aestronglyMeasurable ?_
    filter_upwards [hle] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (gapNonneg (a.nonneg x) (hw.tuplePositive ht x))]
    exact hx
  refine ⟨hi,(integral_mono_ae hi (h1.add h2) hle).trans ?_⟩
  rw [integral_add' h1 h2,integral_const_mul,integral_const_mul]
  simp only [Pi.sub_apply]
  have hn := (draw_rate hd hu).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hd.1 hd.2 (show drawEx θ ≤ 1/3 from min_le_right _ _))
      drawConstant_pos.le)
  have hc := hd.1
  have hx := mul_le_mul_of_nonneg_left (a.weighted hw hp ht hd hq hs hu) (zero_le_one.trans draw_slope)
  have hy := mul_le_mul_of_nonneg_left a.near (show 0 ≤ 4*s*|log δ| by positivity)
  have hz := mul_le_mul_of_nonneg_right hn (abs_nonneg (log δ))
  unfold drawKLRate
  unfold bridgeScale at *
  linarith [mul_pos drawConstant_pos (rpow_pos_of_pos hc (drawEx θ))]

end P23081.V3

