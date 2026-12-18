import CollisionBudget
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {b q : Kernel} {F G Z : Phase d → ℝ≥0∞} {f : Vel d → ℝ} {γ : ℝ} {C : ℝ≥0∞}

theorem Budget.integrate (h : Budget b q γ f F G Z C) (a : AngularFamily d b)
    (t : Charge d b q) (hf : Measurable f) (hF : Measurable F) (hG : Measurable G)
    (hZ : Measurable Z) :
    area d * invoice (rawQ d b q γ) F ≤
      C * collisions (coupled γ b) (changeLog f) +
      (area d * (∫⁻ p, G p) + area d * (∫⁻ p, Z p)) := by
  haveI : NeZero d := ⟨by have := a.dim; omega⟩
  have u := basic_charge d b
  have hg := scaleBack_meas (a.rawA_meas γ) hG
  have hz := scaleBack_meas (a.rawA_meas γ) hZ
  have hd := changeLog_meas hf
  have hi := u.tariff_meas a γ
  have hc := a.coupled_meas γ
  have h' : ∀ {g : Phase d → ℝ≥0∞}, Measurable g →
      collisions (tariff b unitCost γ) (fun z => scaleBack (rawA d b γ) g z.1) ≤
      area d * ∫⁻ p, g p := by
    intro g hm
    rw [u.integrate a γ (scaleBack_meas (a.rawA_meas γ) hm)]
    exact mul_le_mul_of_nonneg_left (invoice_le g) (zero_le _)
  have hr : collisions (tariff b unitCost γ) (fun z => scaleBack (rawA d b γ) Z z.2) ≤
      area d * ∫⁻ p, Z p := (collision_reversal hi
    (F:=fun z => scaleBack (rawA d b γ) Z z.1) (hz.comp measurable_fst)).le.trans (h' hZ)
  refine le_trans ?_ (add_le_add le_rfl (add_le_add (h' hG) hr))
  rw [← t.integrate a γ hF,collisions_eq (F:=fun z => F z.1) (t.tariff_meas a γ)
      (hF.comp measurable_fst),collisions_eq hc hd,
      collisions_eq (F:=fun z => scaleBack (rawA d b γ) G z.1) hi (hg.comp measurable_fst),
      collisions_eq (F:=fun z => scaleBack (rawA d b γ) Z z.2) hi (hz.comp measurable_snd),
      ← lintegral_const_mul _ (integrand_meas hc hd),
      ← lintegral_add_left (integrand_meas (F:=fun z => scaleBack (rawA d b γ) G z.1) hi
        (hg.comp measurable_fst)),
      ← lintegral_add_left (measurable_const.mul (integrand_meas hc hd))]
  exact lintegral_mono (h.point a t)

def toll (d : ℕ) (C : ℝ≥0∞) := (area d)⁻¹ * (C*4)
theorem toll_fin (hd : 2 ≤ d) (hC : C ≠ ⊤) : toll d C ≠ ⊤ :=
  ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (area_pos hd).ne') (by finiteness)

theorem Budget.bound (h : Budget b q γ f F G Z C) (a : AngularFamily d b)
    (t : Charge d b q) (hf : Measurable f) (hF : Measurable F) (hG : Measurable G)
    (hZ : Measurable Z) :
    invoice (rawQ d b q γ) F ≤ toll d C * diss (coupled γ b) f +
      ((∫⁻ p, G p) + ∫⁻ p, Z p) := by
  have hh := h.integrate a t hf hF hG hZ
  have hm := mul_le_mul_of_nonneg_left hh (zero_le (area d)⁻¹)
  rw [← mul_assoc,ENNReal.inv_mul_cancel (area_pos a.dim).ne' (area_fin d),one_mul,
    ← mul_add (area d),mul_add,← mul_assoc (area d)⁻¹ (area d),
    ENNReal.inv_mul_cancel (area_pos a.dim).ne' (area_fin d),one_mul] at hm
  rw [toll,diss_eq,mul_assoc (area d)⁻¹,mul_assoc C,← mul_assoc 4,
    ENNReal.mul_inv_cancel (by norm_num : (4:ℝ≥0∞) ≠ 0) (by finiteness),one_mul]
  exact hm

end P23081.V3

