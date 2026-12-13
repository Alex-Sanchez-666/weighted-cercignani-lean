import TailAbsorption
open MeasureTheory Real Set Filter
namespace P23081
variable {g : R3 → ℝ} {x y : R3}
open scoped Classical NNReal ContDiff
variable {K : Kernel} {k R H D ν r t : ℝ} {w : ℝ → ℝ}

theorem isotropicCutoff (h : K.γ ≤ 1) : CutoffRegime (isotropicKernel K) := by
  have hc : Continuous (folded (isotropicKernel K).b) := by
    change Continuous (fun t => (1/4+1/4)*sin t)
    fun_prop
  have hs : 0 < surface.real univ :=
    ENNReal.toReal_pos (Measure.measure_univ_ne_zero.mpr surfaceNotZero) (measure_ne_top _ _)
  refine ⟨h,(hc.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self,
    surface.real univ*(1/4),by positivity,?_⟩
  intro x y _ _
  have he : angularMinimum (isotropicKernel K) x y = fun _ => 1/4 := by
    funext z
    norm_num [angularMinimum,symAngular,isotropicKernel,hardSection]
  rw [he,integral_const,smul_eq_mul]

theorem CutoffRegime.coercive (hk : CutoffRegime K) : Spectral K K.γ :=
  cutoffSpectral hk (spectralOfTail (Or.inl (isotropicCutoff hk.1)) (isotropicWindow K).estimate)

theorem GrazingRegime.coercive (hk : GrazingRegime K ν) : Spectral K (K.γ+ν) :=
  spectralOfTail (Or.inr ⟨ν,hk⟩) hk.windowFamily.estimate

def PaperRegime (K : Kernel) (ν : ℝ) : Prop :=
  ν = 0 ∧ CutoffRegime K ∨ GrazingRegime K ν

theorem PaperRegime.coercive (hk : PaperRegime K ν) : Spectral K (K.γ+ν) := by
  rcases hk with ⟨rfl,h⟩|h
  · simpa using h.coercive
  exact h.coercive

theorem PaperRegime.growth (hk : PaperRegime K ν) : AngularGrowth K ν ∧ 0 ≤ ν := by
  rcases hk with ⟨rfl,h⟩|h
  · exact ⟨cutoffGrowth K h.2.1,le_rfl⟩
  exact ⟨h.growth,h.positive.le⟩
end P23081
