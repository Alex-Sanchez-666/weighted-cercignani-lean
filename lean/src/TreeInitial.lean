import TreeStart
open MeasureTheory Real Set Filter
namespace P23081
variable {h : R3 → ℝ} {T e A B d : ℝ} {f : GasField} {s : ℕ}

theorem contactAtZero (f : GasField) (d : ℝ) : contactWeight f d 0 = startWeight f d := by
  funext z
  have hh : ParticlePath d 0 (rewind d 0 z) 0 z := by
    rw [rewind,evolveZero,turnTwice]
    rcases z with ⟨n,x,v⟩
    simpa using (ParticlePath.flight (d := d) (le_refl (0:ℝ)) x v)
  rw [contactWeight,if_pos hh,movingWeight,Function.comp_apply,rewind,evolveZero,turnTwice]

theorem CloudWindow.startTotal (hw : CloudWindow h T e A B f) (hp : GasProfile h) (d : ℝ) :
    (∑' n, poissonWeight (d^2)⁻¹ n *
      ∫⁻ y : GasTuple n, startWeight f d (packSector n y)) = 1 := by
  haveI := hw.prepared hp
  haveI : IsProbabilityMeasure (initialEnsemble h e d) := cloudProb _ (hardNormalized (by positivity) d)
  have he : initialEnsemble h e d univ = 1 := measure_univ
  rw [hw.startLaw hp,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    sectorVolume,poissonCloud,lintegral_sum_measure] at he
  simp_rw [lintegral_smul_measure,smul_eq_mul,lintegral_map (hw.startMeas d) (packSectorMeas _)] at he
  exact he

theorem CloudWindow.startPointwise (hw : CloudWindow h T e A B f) (hp : GasProfile h)
    (d : ℝ) (x : GasTuple s) : contactSeries f d s 0 x ≤ tupleDensity f 0 x := by
  have hz := left_mem_Icc.mpr hw.time.pos.le
  unfold contactSeries
  rw [contactAtZero]
  apply ENNReal.toReal_le_of_le_ofReal (hw.tuplePositive hz x).le
  calc
    _ ≤ ENNReal.ofReal (tupleDensity f 0 x) * (∑' n, poissonWeight (d^2)⁻¹ n *
        ∫⁻ y : GasTuple n, startWeight f d (packSector n y)) := by
      rw [← ENNReal.tsum_mul_left]
      apply ENNReal.tsum_le_tsum
      intro n
      rw [mul_left_comm (ENNReal.ofReal _),← lintegral_const_mul _
        (show Measurable (fun y => startWeight f d (packSector n y)) from (hw.startMeas d).comp (packSectorMeas n))]
      exact mul_le_mul_left' (lintegral_mono fun y => hw.startSplit d x y) _
    _ = _ := by rw [hw.startTotal hp,mul_one]

theorem CloudWindow.startTreeCap (hw : CloudWindow h T e A B f) (hp : GasProfile h)
    (d : ℝ) (x : GasTuple s) :
    |contactSeries f d s 0 x| ≤ treeCap treeRadius treeSlope 0 (treeEnergy x) s := by
  rw [abs_of_nonneg (show 0 ≤ contactSeries f d s 0 x from ENNReal.toReal_nonneg)]
  refine (hw.startPointwise hp d x).trans (le_trans ?_ (treeGaussian le_rfl x))
  have hz := left_mem_Icc.mpr hw.time.pos.le
  have hu (z : GasState) : gasSection f 0 z ≤ 3/2 * gasSection freeCloud 0 z := by
    simp only [gasSection,hw.atZero,freeCloud,zero_smul,sub_zero]
    rw [mul_comm (3/2:ℝ)]
    apply mul_le_mul_of_nonneg_left _ (mul_pos (Mpos _) (Mpos _)).le
    unfold perturb
    linarith [(abs_le.mp (hw.small z.2)).2]
  simpa only [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    tupleDensity] using Finset.prod_le_prod (s := Finset.univ)
      (fun i _ => (show 0 ≤ gasSection f 0 (x i) from hw.mild.nonneg 0 hz _ _)) (fun i _ => hu (x i))
end P23081
