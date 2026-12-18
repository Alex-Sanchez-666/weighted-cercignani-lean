import AbsoluteMoments
open MeasureTheory Real Filter Topology
namespace P23081

def LocalCloudMoments (x : R3) (f : R3 → ℝ) : Prop :=
  PhysicalIntegrable f ∧ (∫ v, f v) = M x ∧ (∫ v, f v • v) = 0 ∧
    (∫ v, f v*‖v‖^2) = 3*M x

theorem rescaleMoments {f : R3 → ℝ} (hi : PhysicalIntegrable f)
    (ha : AbsoluteMoments f) (x : R3) : LocalCloudMoments x (fun v => M x*f v) := by
  unfold LocalCloudMoments PhysicalIntegrable
  simp_rw [mul_smul,mul_assoc]
  refine ⟨⟨hi.1.const_mul _,hi.2.1.smul (M x),hi.2.2.const_mul _⟩,?_,?_,?_⟩
  · rw [integral_const_mul,ha.1,mul_one]
  · rw [integral_smul,ha.2.1,smul_zero]
  rw [integral_const_mul,ha.2.2,mul_comm]

theorem freeLocalMoments (x : R3) : LocalCloudMoments x (freeCloud 0 x) := by
  have hi : PhysicalIntegrable M := schwartzPhysical schwartzMaxwell
  rw [show freeCloud 0 x = fun v => M x*M v by funext v; simp [freeCloud]]
  exact rescaleMoments hi ⟨maxwellMass,maxwellMomentum,maxwellEnergy⟩ x

theorem SphereWitness.localMoments {k a b : ℝ} {g : ℝ → ℝ} (hw : SphereWitness k a b g) :
    ∀ᶠ e in 𝓝 (0:ℝ), ∀ x, LocalCloudMoments x (initialCloud (liftG g) e x) := by
  filter_upwards [hw.normalized] with e he x
  have heq : initialCloud (liftG g) e x = fun v => M x*density g e v := by
    funext v
    simp [initialCloud,freeCloud,density,perturb,mul_assoc]
  rw [heq]
  exact rescaleMoments he.2.1 he.2.2 x
end P23081
