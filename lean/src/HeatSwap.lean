import HeatLoss
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}
variable {a R t : ℝ}

lemma tensor_swap (f g : Vel d → ℝ) (p : Phase d) :
    tensor2 f g p.swap = tensor2 g f p := mul_comm _ _

lemma CoversLoss.transpose {f g h : Vel d → ℝ} {U : Phase d → ℝ} {q : Kernel}
    (hl : CoversLoss f (tensor2 g h) U q) :
    CoversLoss f (tensor2 h g) (U ∘ Prod.swap) q := by
  intro p p' r θ hf hx
  simpa only [tensor_swap,comp_apply] using hl hf.symm_leg (by simpa only [tensor_swap] using hx)

lemma invoice_swap {P : ℝ → ℝ} (hp : Measurable P) {U : Phase d → ℝ} (hu : Measurable U) :
    invoice P (fun p => ENNReal.ofReal ((U ∘ Prod.swap) p)) =
      invoice P (fun p => ENNReal.ofReal (U p)) := by
  have hm : Measurable (fun p : Phase d =>
      ENNReal.ofReal (P (radius p)) * ENNReal.ofReal (U p)) := by fun_prop
  rw [invoice,invoice,show (volume : Measure (Phase d)) = volume.prod volume from rfl,
    ← (Measure.measurePreserving_swap (μ:=volume) (ν:=volume)).lintegral_comp hm]
  apply lintegral_congr; intro p
  have he : radius p.swap = radius p := norm_sub_rev _ _
  simp only [comp_apply,he]

def thermalBill (d : ℕ) (γ R t : ℝ) (b : ℝ → ℝ) :=
  area d * invoice (rawQ d (fun _ => b) (heatCost R) γ)
    (fun p : Phase d => ENNReal.ofReal (heatPay R t p))

lemma TwoHeat.both_debits (h : TwoHeat a R t) {b : ℝ → ℝ} (hb : Angular d b) (γ : ℝ) :
    debit (d:=d) (product γ b) (twoMix a R t) (tensor2 (cool R⁻¹) (cool t)) ≤ thermalBill d γ R t b ∧
    debit (d:=d) (product γ b) (twoMix a R t) (tensor2 (cool t) (cool R⁻¹)) ≤ thermalBill d γ R t b := by
  have hc := heat_charge d (fun _ => b) h.radius
  have hf := (twoMix_cont (d:=d) a R t).measurable
  refine ⟨CoversLoss.bound (h.pay (d:=d)) hb.family hc γ hf
    (tensor_meas (cool_cont _).measurable (cool_cont _).measurable) (heatPay_meas _ _),?_⟩
  have hi := CoversLoss.bound (CoversLoss.transpose (h.pay (d:=d))) hb.family hc γ hf
    (tensor_meas (cool_cont _).measurable (cool_cont _).measurable)
      ((heatPay_meas R t).comp measurable_swap)
  rw [invoice_swap (hc.raw_meas hb.family γ) (heatPay_meas _ _)] at hi
  exact hi
end P23081.V3

