import FiniteScale
open MeasureTheory Real Set Filter Topology
open scoped ContDiff
namespace P23081
variable {ι Y : Type*} [MeasurableSpace Y] {l : Filter ι} {ε δ : ι → ℝ}
    {h : R3 → ℝ} {f : ι → Snapshot → Y} {g : ι → Y → Snapshot}

noncomputable def observedError (f : Snapshot → Y) (h : R3 → ℝ) (e d : ℝ) :=
  bayes ((initialLaw d maxwellLaw).map (f ∘ forgetLabels))
    ((initialLaw d (preparation (perturb h e))).map (f ∘ forgetLabels))

theorem observedLimit (he : Tendsto ε l (𝓝[>] 0))
    (hs : ContDiff ℝ ∞ h) (hc : HasCompactSupport h) (hm : (∫ x, M x*h x) = 0)
    (hf : ∀ i, Measurable (f i)) (hg : ∀ i, Measurable (g i))
    (hrec : ∀ᶠ i in l, ∀ᵐ y ∂(initialLaw (δ i) maxwellLaw).map forgetLabels, g i (f i y) = y)
    {b : ℝ} (hb : Tendsto (fun i => bayes (initialLaw (δ i) maxwellLaw)
      (initialLaw (δ i) (preparation (perturb h (ε i))))) l (𝓝 b)) :
    Tendsto (fun i => observedError (f i) h (ε i) (δ i)) l (𝓝 b) := by
  apply hb.congr'
  have hp := (he.mono_right nhdsWithin_le_nhds).eventually
    (perturbClass (by norm_num : (0:ℝ)<1/2) (by norm_num) (by norm_num : (1:ℝ)<2) hs hc)
  filter_upwards [hp,hrec] with i hi hr
  have hm' : (∫ x, M x * (perturb h (ε i) x-1)) = 0 := by
    simp_rw [show ∀ x, M x * (perturb h (ε i) x-1) = ε i * (M x * h x) by intro x; unfold perturb; ring]
    rw [integral_const_mul,hm,mul_zero]
  exact (recoveredSnapshot hi hm' (hf i) (hg i) hr).symm

theorem testingLimits [l.IsCountablyGenerated]
    (he : Tendsto ε l (𝓝[>] 0)) (hd : Tendsto δ l (𝓝[>] 0))
    (hs : ContDiff ℝ ∞ h) (hc : HasCompactSupport h) (hm : (∫ x, M x*h x) = 0)
    (hI : 0 < energy 0 h)
    (hf : ∀ i, Measurable (f i)) (hg : ∀ i, Measurable (g i))
    (hrec : ∀ᶠ i in l, ∀ᵐ y ∂(initialLaw (δ i) maxwellLaw).map forgetLabels, g i (f i y) = y) :
    (∀ τ : ℝ, 0 ≤ τ → Tendsto (fun i => ε i / δ i) l (𝓝 τ) →
      Tendsto (fun i => observedError (f i) h (ε i) (δ i)) l
        (𝓝 (normalCDF (-(τ*√(energy 0 h))/2)))) ∧
    (Tendsto (fun i => ε i / δ i) l atTop →
      Tendsto (fun i => observedError (f i) h (ε i) (δ i)) l (𝓝 0)) :=
  ⟨fun _ ht hr => observedLimit he hs hc hm hf hg hrec (finiteScale he hd hr ht hs hc hm hI),
   fun hr => observedLimit he hs hc hm hf hg hrec (infiniteScale he hd hr hs hc hm hI)⟩
end P23081
