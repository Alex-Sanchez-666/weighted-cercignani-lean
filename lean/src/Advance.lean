import AngularMass
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

def arrive (L r : ℝ) (k σ : Dir d) := (finalPair (steps L r) (k,σ)).2

def advance (b : ℝ → ℝ) (L r : ℝ) (k : Dir d) : Measure (Dir d) :=
  let w := fun σ => draw b r (arc (k,σ))
  (∫⁻ σ, w σ ∂surf d)⁻¹ • ((surf d).withDensity w).map (arrive L r k)

variable {b : ℝ → ℝ} {L r : ℝ}

@[fun_prop] theorem arrive_meas (L r : ℝ) (k : Dir d) : Measurable (arrive L r k) :=
  ((finalPair_meas (steps_meas L r)).comp (measurable_const.prodMk measurable_id)).snd

@[fun_prop] theorem draw_arc_meas (h : Measurable b) (r : ℝ) (k : Dir d) :
    Measurable (fun σ => draw b r (arc (k,σ))) :=
  (draw_meas h r).comp (arc_cont.measurable.comp (measurable_const.prodMk measurable_id))

theorem Angular.advance_prob (h : Angular d b) (hr : 0 < r) (L : ℝ) (k : Dir d) :
    IsProbabilityMeasure (advance b L r k) := by
  constructor
  dsimp only [advance]
  rw [Measure.smul_apply,Measure.map_apply (arrive_meas L r k) MeasurableSet.univ,
    preimage_univ,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ,smul_eq_mul,h.mass,
    ENNReal.inv_mul_cancel (h.mass_pos hr).ne' (zMass_fin _ _ _)]

theorem advance_support (hb : Measurable b) (hL : 1 ≤ L) (hr : 4*L ≤ r) (k : Dir d) :
    ∀ᵐ σ ∂advance b L r k, arc (k,σ) ∈ Icc (L/r) (π/2) := by
  apply Measure.ae_smul_measure
  apply (ae_map_iff (arrive_meas L r k).aemeasurable
      ((arc_cont.measurable.comp (measurable_const.prodMk measurable_id)) measurableSet_Icc)).mpr
  apply (ae_withDensity_iff (draw_arc_meas hb r k)).mpr
  filter_upwards with σ hσ
  have ho : arc (k,σ) ∈ front := by
    by_contra hn
    simp [draw,foldB,hn] at hσ
  change arc (finalPair (steps L r) (k,σ)) ∈ _
  rw [arc_pushed hL hr ho]
  exact (steps_geometry hL hr ho).2.1

theorem advance_int (hb : Measurable b) (k : Dir d) {F : Dir d → ℝ≥0∞}
    (hF : Measurable F) :
    (∫⁻ σ, F σ ∂advance b L r k) =
    (∫⁻ σ, draw b r (arc (k,σ)) ∂surf d)⁻¹ *
      ∫⁻ σ, draw b r (arc (k,σ)) * F (arrive L r k σ) ∂surf d := by
  dsimp only [advance]
  rw [lintegral_smul_measure,smul_eq_mul,lintegral_map hF (arrive_meas L r k),
      lintegral_withDensity_eq_lintegral_mul _ (draw_arc_meas hb r k)
        (show Measurable (fun σ => F (arrive L r k σ)) from hF.comp (arrive_meas L r k))]
  rfl

def avgAdvance (b : ℝ → ℝ) (L r : ℝ) (F : Pair d → ℝ≥0∞) :=
  ∫⁻ k, ∫⁻ σ, F (k,σ) ∂advance b L r k ∂surf d

theorem Angular.average (h : Angular d b) (L r : ℝ) {F : Pair d → ℝ≥0∞}
    (hF : Measurable F) :
    avgAdvance b L r F = (zMass d b r)⁻¹ *
      ∫⁻ p, draw b r (arc p) * F (finalPair (steps L r) p) ∂surfPair d := by
  have hm : Measurable (fun p : Pair d => draw b r (arc p) * F (finalPair (steps L r) p)) :=
    ((draw_meas h.meas r).comp arc_cont.measurable).mul (hF.comp (finalPair_meas (steps_meas L r)))
  rw [lintegral_prod _ hm.aemeasurable,← lintegral_const_mul _ hm.lintegral_prod_right']
  apply lintegral_congr; intro k
  rw [advance_int h.meas _ (by fun_prop),h.mass]
  rfl

theorem Angular.symmetric (h : Angular d b) (L r : ℝ) {F : Pair d → ℝ≥0∞}
    (hF : Measurable F) :
    avgAdvance b L r (fun p => F p.swap) = avgAdvance b L r F := by
  rw [h.average L r (by fun_prop),h.average L r hF]
  exact congrArg _ (orbit_symm (draw_meas h.meas r) (steps_meas L r) hF)

end P23081.V3

