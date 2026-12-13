import TailReduction
import PairSymmetry
import CollisionGeometry
open MeasureTheory Real Set Filter
namespace P23081
variable {g : R3 → ℝ} {x y : R3}

noncomputable def pairRatio (K : Kernel) (p : PairState) :=
  M p.1.1*M p.1.2*‖relVel p.1‖^K.γ * |folded K.b (collisionAngle p)| /
    (‖relVel p.1‖ * (sin (collisionAngle p)/2))

theorem pairRatioMeas (K : Kernel) : Measurable (pairRatio K) := by
  have ha := collisionAngleMeas
  have hb := K.meas
  unfold pairRatio folded relVel M gaussian
  fun_prop

theorem pairRatioTime (K : Kernel) (z : Phase) :
    pairRatio K (exchange (pairMap z)) = pairRatio K (pairMap z) := by
  have he : M (pairMap z).2.1 * M (pairMap z).2.2 =
    M (pairMap z).1.1*M (pairMap z).1.2 := balance _ _ _ _
  unfold pairRatio
  rw [collisionAngleSwap]
  simp only [exchange,Prod.fst_swap,he,pairRelativeNorm]
  rfl

theorem pairRatioLabels (K : Kernel) (p : PairState) :
    pairRatio K (relabel p) = pairRatio K p := by
  have hh : ‖relVel p.1.swap‖ = ‖relVel p.1‖ := norm_sub_rev _ _
  unfold pairRatio
  rw [collisionAngleLabels]
  simp only [relabel,Prod.fst_swap,Prod.snd_swap,hh,mul_comm (M p.1.2) (M p.1.1)]

theorem pairRatioLaw (K : Kernel) {F : PairState → ENNReal} (hm : Measurable F) :
    (∫⁻ p, ENNReal.ofReal (pairRatio K p) * F p ∂pairLaw) =
      ∫⁻ z, F (pairMap z) ∂collisionMeasure K := by
  rw [pairLaw,lintegral_map ((pairRatioMeas K).ennreal_ofReal.mul hm) pairMapMeas,densityLaw,
    lintegral_withDensity_eq_lintegral_mul _ hardWeightMeas.ennreal_ofReal,
    collisionMeasure,lintegral_withDensity_eq_lintegral_mul _ (weight_meas K).ennreal_ofReal]
  all_goals try exact hm.comp pairMapMeas
  all_goals try exact ((pairRatioMeas K).ennreal_ofReal.mul hm).comp pairMapMeas
  apply lintegral_congr_ae
  filter_upwards [velocityNe,ae_angle,hardWeightPositive] with z hn ht hu
  simp only [Pi.mul_apply]
  rw [← mul_assoc,← ENNReal.ofReal_mul hu.le,pairRatio,collisionAngleMap hn ht]
  change ENNReal.ofReal (hardWeight z * (weight K z / hardWeight z)) * _ = _
  rw [mul_div_cancel₀ _ hu.ne']
end P23081
