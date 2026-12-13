import CollisionGeometry
open MeasureTheory Real Set Filter
namespace P23081

noncomputable def cutWeight (K : Kernel) (d : ℝ) (z : Phase) :=
  if d ≤ z.2.1 then weight K z else 0

noncomputable def pairFactor (K : Kernel) (d : ℝ) (p : PairState) :=
  let a := collisionAngle p
  let r := ‖relVel p.1‖
  if d ≤ a then M p.1.1*M p.1.2*r^K.γ*|folded K.b a|/(r*(sin a/2)) else 0

theorem factorMeas (K : Kernel) (d : ℝ) : Measurable (pairFactor K d) := by
  have hm : Measurable M := by unfold M gaussian; fun_prop
  have hb : Measurable (folded K.b) := (K.meas.add (K.meas.comp
    (measurable_const.sub measurable_id))).mul measurable_id.sin
  have ha := collisionAngleMeas
  unfold pairFactor relVel
  apply Measurable.ite (measurableSet_le measurable_const ha) _ measurable_const
  fun_prop

theorem factorPull (K : Kernel) (d : ℝ) :
    ∀ᵐ z ∂base, hardWeight z * pairFactor K d (pairMap z) = cutWeight K d z := by
  filter_upwards [velocityNe,ae_angle,hardWeightPositive] with z hn ha hh
  simp only [pairFactor,collisionAngleMap hn ha,cutWeight]
  split
  · exact mul_div_cancel₀ (weight K z) hh.ne'
  · exact mul_zero _

theorem factorSwap (K : Kernel) (d : ℝ) (z : Phase) :
    pairFactor K d (exchange (pairMap z)) = pairFactor K d (pairMap z) := by
  have he : M (pairMap z).2.1*M (pairMap z).2.2 = M z.1.1*M z.1.2 := balance _ _ _ _
  simp only [pairFactor,collisionAngleSwap]
  simp only [exchange,Prod.fst_swap,pairRelativeNorm,he]
  rfl

theorem factorLabels (K : Kernel) (d : ℝ) (p : PairState) :
    pairFactor K d (relabel p) = pairFactor K d p := by
  have hr (x : R3 × R3) : relVel x.swap = -relVel x := by simp [relVel]
  simp only [pairFactor,collisionAngleLabels]
  simp only [relabel,hr,norm_neg,Prod.fst_swap,Prod.snd_swap]
  rw [mul_comm (M p.1.2)]

theorem cutAngleInt (K : Kernel) {d : ℝ} (hd : 0 < d) :
    Integrable (fun a : ℝ × ℝ => if d ≤ a.1 then |folded K.b a.1| else 0) angles := by
  have hb : Measurable (folded K.b) := (K.meas.add (K.meas.comp
    (measurable_const.sub measurable_id))).mul measurable_id.sin
  apply ((angleInt K).div_const (d^2)).mono'
  · exact (Measurable.ite (measurableSet_le measurable_const measurable_fst)
      (hb.abs.comp measurable_fst) measurable_const).aestronglyMeasurable
  filter_upwards with a
  rw [Real.norm_eq_abs]
  split
  · next h =>
    rw [abs_abs,le_div_iff₀ (sq_pos_of_pos hd),mul_comm]
    exact mul_le_mul_of_nonneg_right (by gcongr) (abs_nonneg _)
  · rw [abs_zero]; positivity

theorem cutWeightInt (K : Kernel) {d : ℝ} (hd : 0 < d) : Integrable (cutWeight K d) base := by
  refine ((gaussianPair K.soft).mul_prod (cutAngleInt K hd)).congr ?_
  filter_upwards with z
  simp only [cutWeight,weight]
  split <;> simp
end P23081
