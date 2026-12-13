import ImpactRoot
open MeasureTheory Real Set Filter
namespace P23081
variable {N : ℕ} {d : ℝ} {i j : Fin N} {z : GasTuple N}
attribute [local fun_prop] DifferentiableAt.inner

theorem rootDiff (h : transverse d i j z) : DifferentiableAt ℝ (exitRoot d i j) z := by
  have ha : DifferentiableAt ℝ (qa i j) z := by unfold qa sepV; fun_prop
  have hb : DifferentiableAt ℝ (qb i j) z := by unfold qb sepV sepX; fun_prop
  have hc : DifferentiableAt ℝ (qc i j d) z := by unfold qc sepX; fun_prop
  have hg : DifferentiableAt ℝ (grazingEq d i j) z := by unfold grazingEq; fun_prop
  have hs := hg.sqrt h.2
  have he : 2*qa i j z ≠ 0 := mul_ne_zero (by norm_num) h.1
  unfold exitRoot; fun_prop (disch := assumption)

theorem undoDiff (h : transverse d i j z) : DifferentiableAt ℝ (undoHit d i j) z := by
  have ht := rootDiff h
  have hn : DifferentiableAt ℝ (exitNormal d i j) z := by
    unfold exitNormal sepX sepV; fun_prop
  have hw (k : Fin N) : DifferentiableAt ℝ
      (fun y : GasTuple N => bounce (fun l => (y l).2) i j (exitNormal d i j y) k) z := by
    by_cases hi : k = i
    · simp only [bounce,hi,if_true,kick]; fun_prop
    by_cases hj : k = j
    · simp only [bounce,if_neg hi,if_pos hj,kick]; fun_prop
    simp only [bounce,if_neg hi,if_neg hj]; fun_prop
  apply differentiableAt_pi.mpr
  intro k
  unfold undoHit
  exact (DifferentiableAt.add (by fun_prop : DifferentiableAt ℝ (fun y : GasTuple N => (y k).1) z)
    (ht.smul ((show DifferentiableAt ℝ (fun y : GasTuple N => (y k).2) z by fun_prop).sub (hw k)))).prodMk (hw k)

theorem undoNull {S : Set (GasTuple N)} (hs : sample volume N S = 0) (d : ℝ) (i j : Fin N) :
    sample volume N (undoHit d i j '' (S ∩ {z | transverse d i j z})) = 0 := by
  haveI : (volume : Measure GasState).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure R3) (volume : Measure R3)
  haveI : (sample (volume : Measure GasState) N).IsAddHaarMeasure :=
    Measure.pi.isAddHaarMeasure (fun _ : Fin N => (volume : Measure GasState))
  exact addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero _
    (fun _ hz => (undoDiff hz.2).differentiableWithinAt)
    (measure_mono_null inter_subset_left hs)
end P23081
