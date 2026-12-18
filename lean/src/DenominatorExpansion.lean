import WeightedCubic
import WeightedSigns
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}
variable {g : ℝ → ℝ} {k a b q c e : ℝ}

lemma raw_entropy_eq (g : ℝ → ℝ) (q e : ℝ) :
    entropy3 g q e = raw q (P23081.perturb (liftG g) e) := by
  apply integral_congr_ae
  filter_upwards with x
  rw [density,P23081.perturb,mul_div_cancel_left₀ _ (Mpos x).ne']
  ring

lemma raw_linear (hf : Family k a b (v k) g) (e : ℝ)
    (hq : (q = k-2 ∧ c = a) ∨ (q = k ∧ c = b)) :
    (∫ x, M x*(P23081.perturb (liftG g) e x-1)*speed x^q) = e*c := by
  have hw : ∀ r, 0 < r → ContinuousAt (v k) r := fun _ hr => (regular k _ hr).continuousAt
  have he : (∫ x, (density g e x - M x)*speed x^q) = e*c := by
    rcases hq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact hf.momentCoord hw e 2
    · exact hf.momentCoord hw e 4
  rw [← he]
  apply integral_congr_ae
  filter_upwards with x
  simp only [P23081.perturb,density]
  ring

def SecondOrder (g : ℝ → ℝ) (q c : ℝ) :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ e in 𝓝 (0:ℝ), c*e ≤ entropy3 g q e ∧
    |entropy3 g q e - c*e - e^2 * energy q (liftG g) / 2| ≤ C*|e|^3

theorem second_order (hf : Family k a b (v k) g)
    (hq : (q = k-2 ∧ c = a) ∨ (q = k ∧ c = b)) : SecondOrder g q c := by
  obtain ⟨K,hK⟩ := hf.compactLift.exists_bound_of_continuous hf.1.continuous
  let B := |K|+1
  have hb : 0 < B := by unfold B; positivity
  have hh : ∀ x, |liftG g x| ≤ B := by
    intro x
    rw [← Real.norm_eq_abs]
    exact (hK x).trans ((le_abs_self K).trans (by unfold B; linarith))
  have ht : Tendsto (fun e : ℝ => |e| * B) (𝓝 0) (𝓝 0) := by
    simpa using (continuousAt_id (x:=(0:ℝ))).abs.tendsto.mul_const B
  have ho : FirstOrder g q c := by
    rcases hq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact hf.2.2.2.2.1
    · exact hf.2.2.2.2.2.1
  obtain ⟨_,_,hl⟩ := ho
  refine ⟨B * |energy q (liftG g)|,by positivity,?_⟩
  filter_upwards [hl,ht.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with e he he'
  refine ⟨he.1,?_⟩
  by_cases hz : e = 0
  · subst e
    simp [raw_entropy_eq,raw,P23081.perturb]
  rw [raw_entropy_eq,splitRaw (signed_ratio hf.1 hf.compactLift hb hh hz he'),
    raw_linear hf e hq,mul_comm c,add_sub_cancel_left]
  apply (weighted_cubic hf.1 hf.compactLift hb hh hz he' q).trans
  rw [mul_comm (B * _),← mul_assoc]
  exact mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)

theorem denominator_expansions (k : ℝ) :
    ∃ g, liftG g ≠ 0 ∧ SphereWitness k (c₃ k) (c₄ k) g ∧ BothEnergies k g ∧
      SecondOrder g (k-2) (c₃ k) ∧ SecondOrder g k (c₄ k) := by
  obtain ⟨g,hg⟩ := allWeights k
  exact ⟨g,witness_nonzero hg.fullSphere.1,hg.fullSphere.1,hg.fullSphere.2,
    second_order hg (.inl ⟨rfl,rfl⟩),second_order hg (.inr ⟨rfl,rfl⟩)⟩

end P23081.V3

