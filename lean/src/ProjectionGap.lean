import MeanGap
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

def avgPair (F : Phase d → ℝ) (p : Phase d) :=
  ∫ σ, F (after p σ) ∂uniformDir d

def varianceCost (g : ℝ → ℝ≥0∞) (F : Phase d → ℝ) :=
  ∫⁻ p, g (radius p) * ENNReal.ofReal ((avgPair F p - F p)^2)

variable [NeZero d] {g : ℝ → ℝ≥0∞} {F : Phase d → ℝ}
  {B : Kernel} {b : ℝ → ℝ}

@[fun_prop] theorem avgPair_meas (hF : Measurable F) : Measurable (avgPair F) :=
  (hF.comp after_cont.measurable).stronglyMeasurable.integral_prod_right'.measurable

omit [NeZero d] in
@[simp] theorem avgPair_state (F : Phase d → ℝ) (v : Vel d) (r : Radius) (k : Dir d) :
    avgPair F (state v r.val k) = dirMean (F ∘ state v r.val) := by
  simp [avgPair,after_state,dirMean]

theorem variance_polar (hg : Measurable g) (hF : Measurable F) :
    varianceCost g F =
    ∫⁻ v, ∫⁻ r, g r.val * dirVar (F ∘ state v r.val) ∂rays d := by
  unfold varianceCost
  rw [phase_lintegral (by fun_prop)]
  refine lintegral_congr fun v => lintegral_congr fun r => ?_
  simp only [radius_state,avgPair_state]
  unfold dirVar
  rw [← lintegral_const_mul _ (by fun_prop)]
  rfl

omit [NeZero d] in
theorem at_radius (h : Angular d b) (hdom : Dominates B g (foldB b)) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ r : Radius, ∀ Z : Dir d → ℝ, Measurable Z →
      g r.val * dirVar Z ≤ C * form (rate B r.val) Z := by
  obtain ⟨C,hC,hp⟩ := h.variance
  refine ⟨C,hC,?_⟩
  intro r Z hZ
  refine (mul_le_mul_of_nonneg_left (hp Z hZ) (zero_le _)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hdom.form (foldB_meas h.meas) r hZ) (zero_le _)

theorem projected_gap (h : Angular d b) (hB : Measurable (uncurry B)) (hg : Measurable g)
    (hdom : Dominates B g (foldB b)) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ F : Phase d → ℝ, Measurable F →
      varianceCost g F ≤ C * dirForm B F := by
  obtain ⟨C,hC,hc⟩ := at_radius h hdom
  refine ⟨C,hC,?_⟩
  intro F hF
  rw [variance_polar hg hF,dirForm_polar hB hF,← lintegral_const_mul' _ _ hC]
  apply lintegral_mono; intro v
  dsimp only
  rw [← lintegral_const_mul' _ _ hC]
  exact lintegral_mono fun r => hc r _ (hF.comp (state_cont_right _ _).measurable)

omit [NeZero d] in
theorem fixed_angles (h : Angular d b) {γ : ℝ} (hγ : 0 ≤ γ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ δ : ℝ, 0 < δ → ∀ F : Phase d → ℝ, Measurable F →
      (∫⁻ p in {p : Phase d | δ ≤ radius p}, ENNReal.ofReal ((avgPair F p - F p)^2)) ≤
      C * ENNReal.ofReal (δ^(-γ)) * dirForm (product γ b) F := by
  haveI : NeZero d := ⟨by have := h.dim; omega⟩
  obtain ⟨C,hC,hc⟩ := projected_gap h (product_meas h.meas γ)
    (by fun_prop) (product_dominates γ b)
  refine ⟨C,hC,?_⟩
  intro δ hδ F hF
  have ha : (∫⁻ p in {p : Phase d | δ ≤ radius p}, ENNReal.ofReal ((avgPair F p - F p)^2)) ≤
      ENNReal.ofReal (δ^(-γ)) * varianceCost (fun r => ENNReal.ofReal (r^γ)) F := by
    unfold varianceCost
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine le_trans (setLIntegral_mono' (measurableSet_le measurable_const radius_cont.measurable) ?_)
      (setLIntegral_le_lintegral _ _)
    intro p hp
    dsimp only
    rw [← mul_assoc,← ENNReal.ofReal_mul (by positivity),Real.rpow_neg hδ.le,inv_mul_eq_div]
    refine le_mul_of_one_le_left' ?_
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal ((one_le_div (by positivity)).mpr
      (Real.rpow_le_rpow hδ.le hp hγ))
  rw [mul_comm C,mul_assoc]
  exact ha.trans (mul_le_mul_of_nonneg_left (hc F hF) (zero_le _))

end P23081.V3

