import MaxwellNormalization
open MeasureTheory Real Filter Topology
open scoped SchwartzMap
namespace P23081

def PhysicalIntegrable (f : R3 → ℝ) : Prop :=
  Integrable f ∧ Integrable (fun x => f x • x) ∧ Integrable (fun x => f x*‖x‖^2)

theorem schwartzPhysical (f : 𝓢(R3, ℝ)) : PhysicalIntegrable f := by
  refine ⟨f.integrable,?_,?_⟩
  · apply (f.integrable_pow_mul volume 1).mono' (f.continuous.smul continuous_id).aestronglyMeasurable
    exact Eventually.of_forall fun x => by simp [norm_smul,mul_comm]
  apply (f.integrable_pow_mul volume 2).mono'
    (f.continuous.mul (continuous_id.norm.pow 2)).aestronglyMeasurable
  exact Eventually.of_forall fun x => by simp [norm_mul,mul_comm]

def AbsoluteMoments (f : R3 → ℝ) : Prop :=
  (∫ x, f x) = 1 ∧ (∫ x, f x • x) = 0 ∧ (∫ x, f x*‖x‖^2) = 3

theorem fixedIffAbsolute {f : R3 → ℝ} (hi : PhysicalIntegrable f) :
    FixedMoments f ↔ AbsoluteMoments f := by
  have hm : PhysicalIntegrable M := schwartzPhysical schwartzMaxwell
  unfold FixedMoments AbsoluteMoments
  simp_rw [sub_smul,sub_mul,integral_sub hi.1 hm.1,integral_sub hi.2.1 hm.2.1,
    integral_sub hi.2.2 hm.2.2,maxwellMass,maxwellMomentum,maxwellEnergy,sub_eq_zero]

theorem SphereWitness.normalized {k a b : ℝ} {g : ℝ → ℝ} (hw : SphereWitness k a b g) :
    ∀ᶠ e in 𝓝 (0:ℝ), (∀ x, 0 < density g e x) ∧ PhysicalIntegrable (density g e) ∧
      AbsoluteMoments (density g e) := by
  obtain ⟨F,hF,_⟩ := hw.schwartz
  filter_upwards [hw.2.2.2.2.2.1] with e he
  have hi := schwartzPhysical (F e)
  rw [show ⇑(F e) = density g e from funext (hF e)] at hi
  exact ⟨fun x => lt_of_lt_of_le (half_pos (Mpos x)) (he x).1,hi,
    (fixedIffAbsolute hi).mp (hw.2.2.2.1 e)⟩
end P23081
