import SupportingBounds
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {B : Kernel} {F G : Event d → ℝ≥0∞}

lemma collision_sum [NeZero d] (hb : Measurable (uncurry B)) (hf : Measurable F) (hg : Measurable G) :
    collisions B (fun z => F z + G z) = collisions B F + collisions B G := by
  rw [collisions_polar hb (hf.add hg),collisions_polar hb hf,collisions_polar hb hg]
  let U := fun z : Vel d × Radius × Pair d =>
    ENNReal.ofReal (B z.2.1.val (arc z.2.2)) *
      F (state z.1 z.2.1.val z.2.2.1,state z.1 z.2.1.val z.2.2.2)
  have hu : Measurable U := by
    unfold U
    exact ((hb.comp ((measurable_subtype_coe.comp measurable_snd.fst).prodMk
      (arc_cont.measurable.comp measurable_snd.snd))).ennreal_ofReal).mul (hf.comp (by
        unfold state assemble; fun_prop))
  have h₁ : Measurable (fun v : Vel d => ∫⁻ r, ∫⁻ p, U (v,r,p) ∂surfPair d ∂rays d) := by
    exact (hu.comp (show Measurable
      (fun z : (Vel d × Radius) × Pair d => (z.1.1,z.1.2,z.2)) by fun_prop)).lintegral_prod_right'.lintegral_prod_right'
  refine Eq.trans ?_ (lintegral_add_left h₁ _)
  apply lintegral_congr; intro v
  have h₂ : Measurable (fun r : Radius => ∫⁻ p, U (v,r,p) ∂surfPair d) :=
    (hu.comp (measurable_const.prodMk measurable_id)).lintegral_prod_right'
  refine Eq.trans ?_ (lintegral_add_left h₂ _)
  apply lintegral_congr; intro r
  have h₃ : Measurable (fun p : Pair d => U (v,r,p)) :=
    hu.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  refine Eq.trans ?_ (lintegral_add_left h₃ _)
  apply lintegral_congr; intro p
  exact mul_add _ _ _

lemma collision_order (B : Kernel) (h : ∀ z, F z ≤ G z) :
    collisions B F ≤ collisions B G :=
  lintegral_mono fun _ => lintegral_mono fun _ => lintegral_mono fun _ =>
    mul_le_mul_of_nonneg_left (h _) (zero_le _)

end P23081.V3

