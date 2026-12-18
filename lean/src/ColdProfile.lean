import ProfileMoment
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {f : Vel d → ℝ} {H₀ R : ℝ}

lemma poly_cold_point (hf : Gas H₀ f) (hR : 1 ≤ R) (k : ℕ) (x : Vel d)
    (hx : x ∈ ({v | R < ‖v‖} ∩ overRatio f)ᶜ) :
    polyField k x * devSq f x ≤ ENNReal.ofReal (R^k) * dens f x +
      (polyField (k+2) x * mm x + polyField k x * mm x) := by
  apply le_trans (mul_le_mul_of_nonneg_left (devSq_le hf.pos _) (zero_le _))
  rw [mul_add,← add_assoc]
  refine add_le_add ?_ le_rfl
  rcases le_or_gt ‖x‖ R with h|h
  · apply le_add_right
    apply mul_le_mul_of_nonneg_right _ (zero_le _)
    apply ENNReal.ofReal_le_ofReal
    exact pow_le_pow_left₀ (by positivity) (max_le hR h) _
  have he : f x ≤ ‖x‖^2 * maxwell x := le_of_not_gt (fun he => hx ⟨h,he⟩)
  apply le_add_left
  rw [polyField,polyField,max_eq_right (hR.trans h.le),pow_add,ENNReal.ofReal_mul
    (by positivity : 0 ≤ ‖x‖^k),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (zero_le _)
  rw [dens,mm,← ENNReal.ofReal_mul (sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal he

lemma poly_cold [NeZero d] (hR : 1 ≤ R) (k : ℕ) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ {f : Vel d → ℝ}, Gas H₀ f →
    (∫⁻ x in ({v | R < ‖v‖} ∩ overRatio f)ᶜ, polyField k x * devSq f x) ≤ D := by
  refine ⟨ENNReal.ofReal (R^k)+(∫⁻ x : Vel d, polyField (k+2) x * mm x)+
    (∫⁻ x : Vel d, polyField k x * mm x),
    ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,poly_mm _⟩,poly_mm _⟩,?_⟩
  intro f hf
  refine (setLIntegral_mono' ((tailMeasSet R).inter (show MeasurableSet (overRatio f) by
    apply measurableSet_lt _ hf.meas; fun_prop)).compl (poly_cold_point hf hR k)).trans ?_
  refine (setLIntegral_le_lintegral _ _).trans ?_
  rw [lintegral_add_left (measurable_const.mul (dens_meas hf.meas)),
    lintegral_add_left ((poly_meas _).mul mm_meas),lintegral_const_mul _ (dens_meas hf.meas),
    hf.massE,mul_one,add_assoc]

end P23081.V3

