import HeatRatio
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}
def heatCost (R : ℝ) : Kernel := fun r θ => min (log R) (r^2*θ^2)

def heatPay (R t : ℝ) (p : Phase d) :=
  128 * heatConstant d * heatSize R p * tensor2 (cool R⁻¹) (cool t) p

variable {a R t : ℝ}

@[fun_prop] lemma heatPay_meas (R t : ℝ) : Measurable (heatPay (d:=d) R t) := by
  unfold heatPay heatSize tensor2; fun_prop

lemma heat_charge (d : ℕ) (b : Kernel) (h : 1 ≤ R) :
    Charge d b (heatCost R) :=
  ⟨by unfold uncurry heatCost; fun_prop,
    fun _ => le_min (Real.log_nonneg h) (by positivity),fun _ => min_le_right _ _⟩

lemma TwoHeat.pay (h : TwoHeat a R t) :
    CoversLoss (d:=d) (twoMix a R t) (tensor2 (cool R⁻¹) (cool t)) (heatPay R t) (heatCost R) := by
  intro p p' r θ hf hx
  have hy : 0 < tensor2 (twoMix a R t) (twoMix a R t) p' := mul_pos (h.pos p'.1) (h.pos p'.2)
  have hp : ∀ x : Phase d, 0 < tensor2 (cool R⁻¹) (cool t) x :=
    fun _ => mul_pos (cool_pos (inv_pos.mpr h.warm) _) (cool_pos h.positive _)
  have hk := heat_const d
  have hs := heat_one R p
  have hb := hp p
  have hm := mul_pos hf.pos hf.ang.1
  have hK : 0 < heatConstant d := by linarith
  have hS : 0 < heatSize R p := by linarith
  rw [heatCost,heatPay,min_mul_of_nonneg _ _ (by positivity)]
  apply le_min
  · apply (supporting_cap hy hx hb.le (hp p').le).trans
    rw [mul_comm (log R),mul_assoc (128 * heatConstant d * heatSize R p),show 128 * heatConstant d * heatSize R p *
        (tensor2 (cool R⁻¹) (cool t) p * log R) =
        tensor2 (cool R⁻¹) (cool t) p * (128 * heatConstant d * heatSize R p * log R) by ring]
    apply mul_le_mul_of_nonneg_left _ hb.le
    have ha := one_le_mul_of_one_le_of_one_le (by linarith : 1 ≤ heatConstant d) h.scale
    linarith only [h.ratio hf,le_mul_of_one_le_right (show 0 ≤ heatConstant d * log R by linarith) hs,
      le_mul_of_one_le_right hS.le ha,show 0 < heatConstant d * heatSize R p * log R by
        have := zero_lt_one.trans_le h.scale; positivity]
  apply (supporting_small hy hx hb (hp p') hm.le (by linarith [norm_nonneg p.2]) (h.exchange hf)).trans
  have hn : (1+‖p.2‖)^2 ≤ 2*heatSize R p := by
    unfold heatSize; nlinarith [sq_nonneg (R⁻¹*‖p.1‖),sq_nonneg (‖p.2‖-1)]
  have hl : 4*(4*(1+‖p.2‖))^2 ≤ 128*heatConstant d*heatSize R p := by
    linarith [mul_le_mul_of_nonneg_right hk hS.le]
  linarith only [mul_le_mul_of_nonneg_right hl
    (by positivity : 0 ≤ tensor2 (cool R⁻¹) (cool t) p * (r*θ)^2)]
end P23081.V3

