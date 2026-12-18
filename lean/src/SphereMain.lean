import FamilyMoments
open MeasureTheory Real Set Filter Topology
open scoped ContDiff
namespace P23081
def SphereWitness (k a b : ℝ) (g : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ (liftG g) ∧ HasCompactSupport (liftG g) ∧
  Function.support (liftG g) ⊆ {x | 1 < ‖x‖ ∧ ‖x‖ < 2} ∧
  (∀ e, FixedMoments (density g e)) ∧
  (∀ e x, 2 ≤ ‖x‖ → density g e x = M x) ∧
  (∀ᶠ e in 𝓝 (0:ℝ), ∀ u, M u/2 ≤ density g e u ∧ density g e u ≤ 3*M u/2) ∧
  FirstOrder g (k-2) a ∧ FirstOrder g k b ∧
  ∀ K : Kernel, Integrable (sphereKernel K (formPair K (liftG g))) sphereBase ∧
    0 < sphereQ K (liftG g) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ e in 𝓝 (0:ℝ),
      Integrable (sphereKernel K (entropyPair K (density g e))) sphereBase ∧
      |sphereD K (density g e) - e^2*sphereQ K (liftG g)| ≤ C*|e|^3

def SphereFailure (g : ℝ → ℝ) (q s : ℝ) : Prop :=
  ∀ K : Kernel, (∀ᶠ e in 𝓝[>] (0:ℝ), e ≤ entropy3 g q (s*e)) ∧
    Tendsto (fun e => sphereD K (density g (s*e)) / entropy3 g q (s*e)) (𝓝[>] (0:ℝ)) (𝓝 0)

def BothEnergies (k : ℝ) (g : ℝ → ℝ) : Prop :=
  ∀ e, FixedWeightedEnergy (k-2) (density g e) ∧ FixedWeightedEnergy k (density g e)

variable {k a b : ℝ} {w : ℝ → Six} {g : ℝ → ℝ}
theorem Family.toSphere (h : Family k a b w g) (hp : ∀ e, FixedMoments (density g e)) :
    SphereWitness k a b g :=
  ⟨h.1,h.compactLift,h.2.1,hp,h.densityTail,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,h.sphereExpansion⟩

theorem Family.fullSphere (h : Family k a b (v k) g) :
    SphereWitness k a b g ∧ BothEnergies k g :=
  ⟨h.toSphere (fun e => (h.allMoments e).1),fun e => (h.allMoments e).2⟩

theorem sphereMain (k : ℝ) (h₀ : k ≠ 0) (h₁ : k ≠ 1) (h₂ : k ≠ 2) :
    ∃ g, SphereWitness k 1 (if k = 3 then 3 else 1) g ∧ BothEnergies k g ∧
      SphereFailure g (k-2) 1 ∧ SphereFailure g k 1 := by
  obtain ⟨g,h⟩ := allWeights k
  simp only [c₃,c₄,if_neg h₀,if_neg h₁,if_neg h₂] at h
  exact ⟨g,h.fullSphere.1,h.fullSphere.2,
    fun K => h.sphereRatio K h.2.2.2.2.1 (by norm_num) (by norm_num),
    fun K => h.sphereRatio K h.2.2.2.2.2.1 (by norm_num) (by split <;> norm_num)⟩

theorem basicContinuous (k r : ℝ) (hr : 0 < r) : ContinuousAt (basic k) r := by
  suffices ContDiffAt ℝ ∞ (basic k) r from this.continuousAt
  rw [contDiffAt_pi]
  have h := contDiffAt_pi.mp (regular k r hr)
  intro i
  fin_cases i
  · exact h 0
  · exact h 1
  · exact h 2
  · exact contDiffAt_const (c := (0:ℝ))
  · exact h 4
  · exact contDiffAt_const (c := (0:ℝ))

theorem spherePhysical (k : ℝ) (h₀ : k ≠ 0) (h₂ : k ≠ 2) :
    ∃ g, SphereWitness k 1 1 g ∧ SphereFailure g (k-2) 1 ∧ SphereFailure g k 1 := by
  obtain ⟨g,h⟩ := physicalWeights k h₀ h₂
  exact ⟨g,h.toSphere (h.physicalMoments (basicContinuous k) (fun _ => ⟨rfl,rfl⟩)),
    fun K => h.sphereRatio K h.2.2.2.2.1 (by norm_num) (by norm_num),
    fun K => h.sphereRatio K h.2.2.2.2.2.1 (by norm_num) (by norm_num)⟩

theorem sphereExceptional :
    (∃ g, SphereWitness 0 1 0 g ∧ BothEnergies 0 g ∧ SphereFailure g (0-2) 1) ∧
    (∃ g, SphereWitness 1 (-1) 1 g ∧ BothEnergies 1 g ∧
      SphereFailure g (1-2) (-1) ∧ SphereFailure g 1 1) ∧
    (∃ g, SphereWitness 2 0 1 g ∧ BothEnergies 2 g ∧ SphereFailure g 2 1) := by
  obtain ⟨x,hx⟩ := allWeights 0
  obtain ⟨y,hy⟩ := allWeights 1
  obtain ⟨z,hz⟩ := allWeights 2
  norm_num [c₃,c₄] at hx hy hz
  exact ⟨⟨x,hx.fullSphere.1,hx.fullSphere.2,
    fun K => hx.sphereRatio K hx.2.2.2.2.1 (by norm_num) (by norm_num)⟩,
    ⟨y,hy.fullSphere.1,hy.fullSphere.2,
    fun K => hy.sphereRatio K hy.2.2.2.2.1 (by norm_num) (by norm_num),
    fun K => hy.sphereRatio K hy.2.2.2.2.2.1 (by norm_num) (by norm_num)⟩,
    ⟨z,hz.fullSphere.1,hz.fullSphere.2,
    fun K => hz.sphereRatio K hz.2.2.2.2.2.1 (by norm_num) (by norm_num)⟩⟩
end P23081
