import PhaseKernel
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

open Metric
open scoped ContDiff
variable {e : ℝ} {p : Phase d}

lemma phase_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x y : E) :
    HasDerivAt (fun t : ℝ => x + t • y) y 0 := by
  simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const y).const_add x

lemma line_value {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ} (hf : Differentiable ℝ F) (x y : E) :
    HasDerivAt (fun t : ℝ => F (x + t • y)) (fderiv ℝ F x y) 0 := by
  have hi := (hf _).hasFDerivAt.comp_hasDerivAt 0 (phase_line x y)
  simpa only [comp_def,zero_smul,add_zero] using hi

lemma generator_orth (i j : Fin d) (p : Phase d) :
    ⟪p.1,(generator i j p).1⟫ + ⟪p.2,(generator i j p).2⟫ = 0 := by
  have he (k : Fin d) (x : Vel d) : ⟪x,unitCoord k⟫ = x k := by
    rw [real_inner_comm]; simp [unitCoord,EuclideanSpace.inner_single_left]
  simp only [generator,relCoord,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,
    inner_sub_right,real_inner_smul_right,inner_neg_right,he,PiLp.sub_apply]
  ring

lemma energy_line (i j : Fin d) (p : Phase d) :
    HasDerivAt (fun t : ℝ => phaseSq (p+t • generator i j p)) 0 0 := by
  let w := generator i j p
  have h := (phase_line p.1 w.1).norm_sq.add (phase_line p.2 w.2).norm_sq
  simp only [zero_smul,add_zero,← mul_add,w,generator_orth,mul_zero] at h
  exact h

lemma kernel_tangent (he : 0 < e) (p : Phase d) (i j : Fin d) :
    classicalField (phaseKernel he) i j p = 0 := by
  have hi := line_value ((kernel_smooth d he).differentiable (by simp)) p (generator i j p)
  have ht : Differentiable ℝ (cutoffSq he) :=
    ((cutoffSq he).contDiff (n:=1)).differentiable le_rfl
  have hu := ((ht _).hasDerivAt.comp 0 (energy_line i j p)).div_const (bumpMass d he)
  rw [mul_zero,zero_div] at hu
  exact hi.unique hu

end P23081.V3

