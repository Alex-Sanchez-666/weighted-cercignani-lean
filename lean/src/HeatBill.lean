import HeatPrice
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}
variable {a t R γ ν : ℝ} {b : ℝ → ℝ}

lemma TwoHeat.invoice_le (h : TwoHeat a R t) (hk : -(d:ℝ) < γ+ν)
    [NeZero d] {C : ℝ} (hc : 0 < C)
    (hr : ∀ r, 0 ≤ r → rawQ d (fun _ => b) (heatCost R) γ r ≤ C * heatLog ν R * r^(γ+ν)) :
    thermalBill d γ R t b ≤
      area d * (ENNReal.ofReal (C * cloudConst d * (R^(γ+ν)*heatLog ν R)) * heatMass d (γ+ν)) := by
  have hp := h.warm
  have hl := zero_lt_one.trans_le h.scale
  have hi : 0 < heatLog ν R := Real.rpow_pos_of_pos hl _
  unfold thermalBill
  apply mul_le_mul_of_nonneg_left _ (zero_le _)
  rw [invoice,← heat_cloud_int hk hp,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono; intro p
  dsimp only
  rw [mul_comm (ENNReal.ofReal (rawQ _ _ _ _ _)),← ENNReal.ofReal_mul (h.pay_nn p),
    ← ENNReal.ofReal_mul (by have := cloud_pos d; positivity),mul_comm (heatPay R t p)]
  apply ENNReal.ofReal_le_ofReal
  apply le_trans (mul_le_mul_of_nonneg_right (hr _ (norm_nonneg _)) (h.pay_nn p))
  rw [mul_assoc (C * heatLog ν R)]
  apply le_trans (mul_le_mul_of_nonneg_left (h.cloud (γ+ν) p) (by positivity))
  exact le_of_eq (by ring)

theorem HeatAngular.bill (h : HeatAngular d b ν) (hg : -(d:ℝ) < γ) :
    ∃ D : ℝ, 0 < D ∧ ∀ {a R t}, TwoHeat a R t →
      thermalBill d γ R t b ≤ ENNReal.ofReal (D * (R^(γ+ν)*heatLog ν R)) := by
  haveI : NeZero d := ⟨by have := h.dim; omega⟩
  obtain ⟨C,hC,hc⟩ := h.bound γ
  let L := area d * (ENNReal.ofReal (C*cloudConst d) * heatMass d (γ+ν))
  have hL : L ≠ ⊤ := by have := area_fin d; unfold L heatMass; finiteness
  refine ⟨L.toReal+1,by positivity,?_⟩
  intro a R t ht
  apply le_trans (ht.invoice_le (by linarith [h.index] : -(d:ℝ) < γ+ν) hC
    (hc R (zero_lt_one.trans_le ht.scale)))
  rw [ENNReal.ofReal_mul (mul_pos hC (cloud_pos d)).le,
    mul_right_comm (ENNReal.ofReal (C*cloudConst d)),← mul_assoc,
    ENNReal.ofReal_mul (by positivity : 0 ≤ L.toReal+1)]
  apply mul_le_mul_of_nonneg_right _ (zero_le _)
  exact (ENNReal.ofReal_toReal hL).ge.trans (ENNReal.ofReal_le_ofReal (by linarith))
end P23081.V3

