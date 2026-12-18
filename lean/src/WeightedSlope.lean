import WeightedIdentity
open MeasureTheory Real Set Filter Topology
namespace P23081
variable {h : R3 → ℝ} {T e A B d t r c C : ℝ} {f : GasField}

variable {k a b q : ℝ} {g : ℝ → ℝ}

noncomputable def entropyChange (g : ℝ → ℝ) (q e : ℝ) :=
  weightedH q (density g e) - weightedH q M

theorem Family.weightedSlope (hf : Family k a b (v k) g)
    (hq : (q = k-2 ∧ c = a) ∨ (q = k ∧ c = b)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ e in 𝓝 (0:ℝ), c*e ≤ entropy3 g q e ∧
      |entropyChange g q e - (1+logPrefactor)*c*e| ≤ C*e^2 := by
  have hw : ∀ r, 0 < r → ContinuousAt (v k) r := fun r hr => (regular k r hr).continuousAt
  have hq' : FirstOrder g q c ∧ ∀ e, FixedWeightedEnergy q (density g e) ∧
      (∫ x, (density g e x-M x)*speed x^q) = e*c := by
    rcases hq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨hf.2.2.2.2.1,fun e => ⟨(hf.allMoments e).2.1,hf.momentCoord hw e 2⟩⟩
    exact ⟨hf.2.2.2.2.2.1,fun e => ⟨(hf.allMoments e).2.2,hf.momentCoord hw e 4⟩⟩
  obtain ⟨⟨K,hK,hu⟩,hh⟩ := hq'
  refine ⟨K,hK,?_⟩
  filter_upwards [hu,hf.2.2.2.1] with e he hd
  have hm : Continuous M := by unfold M gaussian; fun_prop
  have hp (x : R3) : 0 < density g e x := (half_pos (Mpos x)).trans_le (hd x).1
  have hc : HasCompactSupport (density g e-M) := by
    apply HasCompactSupport.intro hf.compactLift
    intro x hx
    have hz : liftG g x = 0 := not_ne_iff.mp fun h => hx (subset_tsupport _ h)
    simp [density,hz]
  have ho : Continuous (density g e) :=
    hm.mul (continuous_const.add (continuous_const.mul hf.1.continuous))
  have ht := (hh e).1
  unfold FixedWeightedEnergy at ht
  refine ⟨he.1,?_⟩
  rw [entropyChange,weightedIdentity ho hp hc,(hh e).2,ht]
  unfold entropy3 at he
  exact abs_le.mpr ⟨by linarith [he.1,mul_nonneg hK (sq_nonneg e)],by linarith [he.2]⟩
end P23081
