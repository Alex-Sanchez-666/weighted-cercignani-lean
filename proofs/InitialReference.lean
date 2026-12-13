import SamplePairs
open MeasureTheory Real Set Filter
namespace P23081
variable {h : R3 → ℝ} {T e A B : ℝ} {f : GasField}

theorem CloudWindow.atZero (hw : CloudWindow h T e A B f) (x v : R3) :
    f 0 x v = M x * M v * perturb h e v := by
  rw [hw.mild.law 0 (left_mem_Icc.mpr hw.time.pos.le)]
  simp [back,initialCloud,freeCloud,duhamel]

theorem CloudWindow.prepared (hw : CloudWindow h T e A B f) (hp : GasProfile h) :
    IsProbabilityMeasure (preparation (perturb h e)) := by
  have hr : RatioClass (1/2) (3/2) (perturb h e) := by
    refine ⟨by norm_num,by norm_num,by norm_num,?_,contDiff_const.add
      (contDiff_const.mul hp.smooth),?_⟩
    · intro x
      have hh := abs_le.mp (hw.small x)
      unfold perturb
      constructor <;> linarith
    apply HasCompactSupport.intro hp.compact
    intro x hx
    have hz : h x = 0 := not_ne_iff.mp (fun hn => hx (subset_tsupport _ hn))
    simp [perturb,hz]
  apply preparationProb hr
  simp_rw [show ∀ x, M x*(perturb h e x-1) = e*(M x*h x) by intro x; unfold perturb; ring]
  rw [integral_const_mul,hp.mass,mul_zero]

theorem CloudWindow.initialLaw (hw : CloudWindow h T e A B f) (hp : GasProfile h) :
    profileLaw (gasSection f 0) = maxwellLaw.prod (preparation (perturb h e)) := by
  have hm : Measurable M := by unfold M gaussian; fun_prop
  have hh : Measurable (perturb h e) := measurable_const.add
    (measurable_const.mul hp.smooth.continuous.measurable)
  rw [preparation,prod_withDensity_right hh.ennreal_ofReal,maxwellLaw,
    prod_withDensity hm.ennreal_ofReal hm.ennreal_ofReal,
    ← withDensity_mul _ (f := fun z : GasState => ENNReal.ofReal (M z.1)*ENNReal.ofReal (M z.2))
      (g := fun z => ENNReal.ofReal (perturb h e z.2)) (by fun_prop) (by fun_prop)]
  unfold profileLaw
  congr 1
  funext z
  rw [gasSection,hw.atZero,ENNReal.ofReal_mul (mul_pos (Mpos _) (Mpos _)).le,
    ENNReal.ofReal_mul (Mpos _).le]
  rfl

noncomputable def initialEnsemble (h : R3 → ℝ) (e d : ℝ) :=
  ensemble (hardCenters (d^2)⁻¹ d) (preparation (perturb h e))

theorem CloudWindow.initialCost (hw : CloudWindow h T e A B f) (hp : GasProfile h)
    {d : ℝ} (hd : d ∈ Ioc 0 1) :
    let J := informationCost d (initialEnsemble h e d) (gasSection f 0)
    0 < J ∧ |J-d/(12*√π)| ≤ exclusionError*d^2 := by
  haveI := hw.prepared hp
  dsimp only [informationCost,initialEnsemble]
  rw [hw.initialLaw hp,poissonSplit]
  exact (initialCostExpansion _ hd).2
end P23081
