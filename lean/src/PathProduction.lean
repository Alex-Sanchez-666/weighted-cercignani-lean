import RawAngular
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {b : Kernel} {L : ℝ} {w : ℝ → ℝ≥0∞} {F : Phase d → ℝ}

def pathPrice (d : ℕ) (L : ℝ) := (area d)⁻¹ * ENNReal.ofReal (4*L^2)

lemma pathPrice_fin (hd : 2 ≤ d) (L : ℝ) : pathPrice d L ≠ ⊤ :=
  ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (area_pos hd).ne') ENNReal.ofReal_ne_top

theorem path_weight (h : AngularFamily d b) (L : ℝ) (hw : Measurable w)
    (hw' : ∀ r, 0 < r → w r ≠ ⊤) (hF : Measurable F) :
    (∫⁻ z, w (radius z.1) * deltaSq F z ∂pathEvents d b L) =
      ∫⁻ v, ∫⁻ r, w r.val * avgAdvance (b r.val) L r.val
        (inc (F ∘ state v r.val)) ∂rays d := by
  rw [pathEvents_int h.meas L (by fun_prop)]
  refine lintegral_congr fun v => lintegral_congr fun r => ?_
  simp only [radius_state]
  unfold avgAdvance
  rw [← lintegral_const_mul' _ _ (hw' _ r.property)]
  apply lintegral_congr; intro k
  dsimp only
  rw [← lintegral_const_mul' _ _ (hw' _ r.property)]
  rfl

theorem AngularFamily.path_control (h : AngularFamily d b) (γ : ℝ) (hL : 1 ≤ L)
    (hw : Measurable w) (hw₀ : ∀ r, 0 < r → r < 4*L → w r = 0)
    (hw' : ∀ r, 0 < r → w r ≤ ENNReal.ofReal (rawA d b γ r))
    (hF : Measurable F) :
    (∫⁻ z, w (radius z.1) * deltaSq F z ∂pathEvents d b L) ≤
      pathPrice d L * dirForm (coupled γ b) F := by
  haveI : NeZero d := ⟨by have := h.dim; omega⟩
  have hf (r : ℝ) (hr : 0 < r) := ne_of_lt (lt_of_le_of_lt (hw' r hr) ENNReal.ofReal_lt_top)
  rw [path_weight h L hw hf hF,dirForm_polar (h.coupled_meas γ) hF,
    ← lintegral_const_mul' _ _ (pathPrice_fin h.dim _)]
  apply lintegral_mono; intro v; dsimp only
  rw [← lintegral_const_mul' _ _ (pathPrice_fin h.dim _)]
  apply lintegral_mono; intro r
  rcases lt_or_ge r.val (4*L) with hr|hr
  · simp only [hw₀ r.val r.property hr,zero_mul,zero_le]
  · exact (mul_le_mul_of_nonneg_right (hw' _ r.property) (zero_le _)).trans
      (h.at_speed γ hL r hr (hF.comp (state_cont_right _ _).measurable))

def charge (d : ℕ) (b : Kernel) (γ L N r : ℝ) :=
  (Ici (4*L)).indicator (fun t => ENNReal.ofReal (min (rawA d b γ t) N)) r
@[fun_prop] lemma charge_meas (h : AngularFamily d b) (γ L N : ℝ) :
    Measurable (charge d b γ L N) :=
  ((h.rawA_meas γ).min measurable_const).ennreal_ofReal.indicator measurableSet_Ici

theorem charged_diss (h : AngularFamily d b) (γ : ℝ) (hL : 1 ≤ L)
    (N : ℝ) {f : Vel d → ℝ} (hf : Measurable f) (hp : ∀ x, 0 ≤ f x) :
    (∫⁻ z, charge d b γ L N (radius z.1) * deltaSq (fluctPair f) z ∂pathEvents d b L) ≤
      pathPrice d L * diss (coupled γ b) f := by
  refine (h.path_control γ hL (charge_meas h γ L N) ?_ ?_ (fluctPair_meas hf)).trans
    (mul_le_mul_of_nonneg_left (fluct_le _ hp) (zero_le _))
  · intro r _ hr
    exact indicator_of_notMem (show r ∉ Ici (4*L) from not_le_of_gt hr) _
  · intro r _
    unfold charge
    by_cases hr : r ∈ Ici (4*L)
    · rw [indicator_of_mem hr]; exact ENNReal.ofReal_le_ofReal (min_le_left _ _)
    · simp [hr]

end P23081.V3

