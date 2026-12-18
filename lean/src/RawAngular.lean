import AngularFamily
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {b : Kernel} {r L : ℝ}

theorem AngularFamily.integral_meas (h : AngularFamily d b) {g : ℝ → ℝ → ℝ}
    (hg : Measurable (uncurry g)) :
    Measurable (fun r => ∫ θ, g r θ ∂beta d (b r)) := by
  let w := fun r θ => ENNReal.ofReal (b r θ * sin θ^(d-2))
  have hm : Measurable (uncurry w) :=
    (h.meas.mul (by exact (measurable_snd.sin.pow_const (d-2)))).ennreal_ofReal
  have he (r : ℝ) : (∫ θ, g r θ ∂beta d (b r)) =
      ∫ θ in front, (w r θ).toReal * g r θ := by
    exact integral_withDensity_eq_integral_toReal_smul
      (show Measurable (w r) from hm.comp (measurable_const.prodMk measurable_id))
      (Eventually.of_forall fun θ => ENNReal.ofReal_lt_top) (g r)
  simp_rw [he]
  exact (hm.ennreal_toReal.mul hg).stronglyMeasurable.integral_prod_right'.measurable

theorem AngularFamily.rawA_meas (h : AngularFamily d b) (γ : ℝ) : Measurable (rawA d b γ) := by
  unfold rawA H
  apply Measurable.mul (by fun_prop)
  exact h.integral_meas (g:=fun r θ => min 1 (r^2*θ^2)) (by unfold uncurry; fun_prop)

theorem AngularFamily.rawK_meas (h : AngularFamily d b) (γ : ℝ) : Measurable (rawK d b γ) := by
  unfold rawK J
  apply Measurable.mul (by fun_prop)
  exact h.integral_meas (g:=fun r θ => log (1+r^2*θ^2)) (by unfold uncurry; fun_prop)

theorem AngularFamily.raw_pos (h : AngularFamily d b) (γ : ℝ) (hr : 0 < r) :
    0 < rawA d b γ r ∧ 0 < rawK d b γ r := by
  have hh := positive_cost (h.each r hr).second (h.each r hr).nonzero hr
  exact ⟨mul_pos (by positivity) hh.1,mul_pos (by positivity) hh.2⟩

theorem AngularFamily.factor (h : AngularFamily d b) (γ : ℝ) (r : Radius)
    {Z : Dir d → ℝ} (hZ : Measurable Z) :
    ENNReal.ofReal (r.val^γ) * form (foldB (b r.val)) Z ≤
      form (rate (coupled γ b) r.val) Z :=
  (product_dominates γ (b r.val)).form (foldB_meas (h.each _ r.property).meas) r hZ

theorem AngularFamily.at_speed (h : AngularFamily d b) (γ : ℝ) (hL : 1 ≤ L)
    (r : Radius) (hr : 4*L ≤ r.val) {Z : Dir d → ℝ} (hZ : Measurable Z) :
    ENNReal.ofReal (rawA d b γ r.val) * avgAdvance (b r.val) L r.val (inc Z) ≤
    ((area d)⁻¹ * ENNReal.ofReal (4*L^2)) * form (rate (coupled γ b) r.val) Z := by
  have hr' : 0 < r.val := r.property
  have ha := h.each r.val hr'
  have hh := (positive_cost ha.second ha.nonzero hr').1
  have he : ENNReal.ofReal (rawA d b γ r.val) * (zMass d (b r.val) r.val)⁻¹ =
      ENNReal.ofReal (r.val^γ) * (area d)⁻¹ := by
    rw [rawA,zMass,ENNReal.ofReal_mul (by positivity),
      ENNReal.mul_inv (Or.inl (area_pos h.dim).ne') (Or.inl (area_fin d))]
    rw [mul_mul_mul_comm, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hh).ne' ENNReal.ofReal_ne_top,mul_one]
  rw [ha.average _ _ (inc_meas hZ),← mul_assoc,he]
  apply le_trans (mul_le_mul_of_nonneg_left (orbit_accumulation ha.meas hL hr hZ) (zero_le _))
  have ht := h.factor γ r hZ
  rw [form_eq (foldB_meas ha.meas) hZ] at ht
  rw [mul_comm (ENNReal.ofReal _),mul_assoc, mul_left_comm (ENNReal.ofReal _),← mul_assoc (area d)⁻¹]
  exact mul_le_mul_of_nonneg_left ht (zero_le _)

end P23081.V3

