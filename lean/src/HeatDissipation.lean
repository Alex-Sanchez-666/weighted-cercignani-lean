import HeatBill
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}
variable {γ ν : ℝ} {b : ℝ → ℝ}

/-- Estimate (6.9) for both two-temperature paths. The exponent ν may also
be any strict majorant of the logarithmic case. -/
theorem HeatAngular.two_temperature (h : HeatAngular d b ν) (hg : -(d:ℝ) < γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a R t}, TwoHeat a R t →
      diss (d:=d) (product γ b) (twoMix a R t) ≤
        ENNReal.ofReal (C * a * R^(γ+ν) * (log R)^(1-ν/2)) := by
  haveI : NeZero d := ⟨by have := h.dim; omega⟩
  obtain ⟨D,hD,hd⟩ := h.bill hg
  refine ⟨2*D,by positivity,?_⟩
  intro a R t ht
  have hi := ht.warm
  have hl := zero_lt_one.trans_le ht.scale
  let V := D * (R^(γ+ν) * heatLog ν R)
  have hv : 0 ≤ V := by unfold V heatLog; positivity
  have ha := (sub_pos.mpr ht.mass.2).le
  have hb := ht.mass.1
  have hf := (twoMix_cont (d:=d) a R t).measurable
  obtain ⟨hx,hy⟩ := ht.both_debits h.toAngular γ
  have hx' : PairBudget (product γ b) (twoMix (d:=d) a R t) (cool R⁻¹) (cool t) V :=
    ⟨hv,hx.trans (hd ht)⟩
  have hy' : PairBudget (product γ b) (twoMix (d:=d) a R t) (cool t) (cool R⁻¹) V :=
    ⟨hv,hy.trans (hd ht)⟩
  have h₁ := cold_free h.family γ hf ht.pos ht.positive ha
  have h₂ : PairBudget (product γ b) (twoMix (d:=d) a R t) (cool R⁻¹) (cool R⁻¹) 0 := by
    simpa only [one_smul] using cold_free h.family γ hf ht.pos (inv_pos.mpr hi) zero_le_one
  have hu : (1-a)*V ≤ V := mul_le_of_le_one_left hv (by linarith)
  have hm := product_meas h.meas γ
  have hk := PairBudget.square hm hf (measurable_const.mul (cool_cont t).measurable)
    (cool_cont R⁻¹).measurable hb.le h₁ ((hy'.sleft ha).mono hu) ((hx'.sright ha).mono hu) h₂
  apply (diss_debit hm hf ht.pos).trans
  apply hk.2.trans
  exact le_of_eq (congrArg ENNReal.ofReal (by unfold V heatLog; ring))
end P23081.V3

