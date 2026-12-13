import WindowJump
open MeasureTheory Real Set Filter
namespace P23081
variable {g : R3 → ℝ} {x y : R3}
open scoped Classical NNReal ContDiff
variable {K : Kernel} {k R H D ν r t : ℝ} {w : ℝ → ℝ}

theorem TailWindow.sum (h : TailWindow K k H R D w) (hg : Measurable g) :
    windowEnergy K k R w g (outerSpeed (R+1)) unitSpeed ≤
      4*((∫⁻ z, windowJump g z ∂windowMeasure K k R w) +
        windowEnergy K k R w g unitSpeed univ +
        2*windowEnergy K k R w g univ (outerSpeed (H-1))) := by
  let F := fun p : PairState => windowTest g unitSpeed univ p.1
  let G := fun p : PairState => windowTest g univ (outerSpeed (H-1)) p.1
  have hf : Measurable F := (windowTestMeas hg unitSpeedMeas MeasurableSet.univ).comp measurable_fst
  have hu : Measurable G := (windowTestMeas hg MeasurableSet.univ (outerMeas _)).comp measurable_fst
  have ha : Measurable (fun z => F (relabel (pairMap z))) :=
    (hf.comp relabelMeas).comp pairMapMeas
  have hb : Measurable (fun z => G (exchange (pairMap z))) :=
    (hu.comp exchangeMeas).comp pairMapMeas
  have hc : Measurable (fun z => G (relabel (exchange (pairMap z)))) :=
    ((hu.comp relabelMeas).comp exchangeMeas).comp pairMapMeas
  have he := h.time (F := fun p => G (relabel p)) (hu.comp relabelMeas)
  refine le_trans (lintegral_mono_ae (h.pointwise g)) ?_
  change (∫⁻ z, 4*(windowJump g z+F (relabel (pairMap z))+G (exchange (pairMap z))+
    G (relabel (exchange (pairMap z)))) ∂windowMeasure K k R w) ≤ _
  rw [lintegral_const_mul' _ _ (by norm_num),lintegral_add_right _ hc,
    lintegral_add_right _ hb,lintegral_add_right _ ha,he,h.labels hu,h.time hu,h.labels hf,
    add_assoc _ _ (∫⁻ z, G (pairMap z) ∂windowMeasure K k R w),← two_mul]
  exact le_rfl

theorem TailWindow.form (h : TailWindow K k H R D w) {C : ℝ≥0}
    (hl : LipschitzWith C g) (a : Coeff) :
    (∫⁻ z, windowJump (g-mode a) z ∂windowMeasure K k R w) ≤
      ENNReal.ofReal (D*(4*quadraticForm K g)) := by
  have he : windowJump (g-mode a) = windowJump g := by
    funext z
    have hh := modeIncrement a z
    have hv : inc (g-mode a) z = inc g z := by
      simp only [inc,Pi.sub_apply] at hh ⊢
      linarith only [hh]
    rw [windowJump,windowJump,hv]
  have ht : (∫⁻ z, windowJump g z ∂collisionMeasure K) = ENNReal.ofReal (4*quadraticForm K g) := by
    rw [quadraticForm,← integral_const_mul,ofReal_integral_eq_lintegral_ofReal
      ((formInt K hl).const_mul 4) (Eventually.of_forall fun z => by positivity)]
    apply lintegral_congr
    intro z
    unfold windowJump
    congr 1
    ring
  rw [he,h.integral (windowJumpMeas hl.continuous.measurable),ENNReal.ofReal_mul h.cost.le,← ht,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro z
  exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (h.ratio (norm_nonneg _) _).1.2)
    (zero_le _)
end P23081
