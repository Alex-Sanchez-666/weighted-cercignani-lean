import FormConvention
import SchwartzFamily
import HardSection
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {a b k : ℝ} {g : ℝ → ℝ}

def sphereLaw (K : P23081.Kernel) : Kernel := product K.γ (foldDensity K.b)

lemma witness_nonzero (hw : SphereWitness k a b g) : liftG g ≠ 0 := by
  intro he
  have hp := (hw.2.2.2.2.2.2.2.2 hardSection).2.1
  simp [he,sphereQ,sphereKernel,formPair] at hp

theorem witness_form (hw : SphereWitness k a b g) (K : P23081.Kernel) :
    0 < linearForm (sphereLaw K) (liftG g) ∧ linearForm (sphereLaw K) (liftG g) ≠ ⊤ ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ e in 𝓝 (0:ℝ),
      diss (sphereLaw K) (density g e) ≠ ⊤ ∧
      |(diss (sphereLaw K) (density g e)).toReal -
        e^2 * (linearForm (sphereLaw K) (liftG g)).toReal| ≤ C*|e|^3 := by
  obtain ⟨_,hq,C,hC,hb⟩ := hw.2.2.2.2.2.2.2.2 K
  obtain ⟨L,hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hw.2.1 hw.1 (by simp)
  unfold sphereLaw
  rw [← sphereQ_agrees K hL,ENNReal.toReal_ofReal hq.le]
  refine ⟨ENNReal.ofReal_pos.mpr hq,ENNReal.ofReal_ne_top,C,hC,?_⟩
  filter_upwards [hb,perturbClass (by norm_num : (0:ℝ) < 1/2)
    (by norm_num) (by norm_num : (1:ℝ) < 2) hw.1 hw.2.1] with e he hr
  have hD : ENNReal.ofReal (sphereD K (density g e)) =
      diss (product K.γ (foldDensity K.b)) (density g e) := sphere_smooth K hr
  rw [← hD,ENNReal.toReal_ofReal]
  · exact ⟨ENNReal.ofReal_ne_top,he.2⟩
  have hp : ∀ x, 0 < density g e x := fun x =>
    mul_pos (by rw [← maxwell_three]; exact maxwell_pos _) (hr.lower.trans_le (hr.bounds x).1)
  have hm : Measurable (density g e) :=
    maxwellSmooth.continuous.measurable.mul
      (measurable_const.add (measurable_const.mul hw.1.continuous.measurable))
  have hx := sphereKernelMeas K (entropyPairMeas K hm)
  apply integral_nonneg_of_ae
  refine (Measure.ae_prod_iff_ae_ae (measurableSet_le measurable_const hx)).mpr ?_
  have hd : ∀ᵐ p : R3 × R3 ∂volume.prod volume, p.1 - p.2 ≠ 0 := by
    refine (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun
      (measurable_fst.sub measurable_snd) measurable_const).compl).mpr ?_
    filter_upwards with v
    have hne : ∀ᵐ w : R3, w ≠ v := by simp [ae_iff]
    exact hne.mono fun w hw => sub_ne_zero.mpr hw.symm
  filter_upwards [hd] with p hdiff
  filter_upwards [almost_interior hdiff] with σ hs
  exact (sphere_point K hp _ _ σ hs.1).1

theorem first_variations (k : ℝ) :
    ∃ g, liftG g ≠ 0 ∧ SphereWitness k (c₃ k) (c₄ k) g ∧ BothEnergies k g := by
  obtain ⟨g,hg⟩ := allWeights k
  exact ⟨g,witness_nonzero hg.fullSphere.1,hg.fullSphere⟩

end P23081.V3

