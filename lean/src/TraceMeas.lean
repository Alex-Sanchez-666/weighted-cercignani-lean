import TraceStep
open MeasureTheory Real Set Filter
open scoped Classical
namespace P23081
variable {s : ℕ} {d t M : ℝ} {p q : TreeField}
def TreeMeas (q : TreeField) := ∀ s, Measurable (Function.uncurry (q s))
variable {X : Type*} [MeasurableSpace X] {x : X → GasTuple s} {w n : X → R3} {r : X → ℝ}
noncomputable def traceFlux (q : TreeField) (d t : ℝ) (x : GasTuple s) (i : Fin s) (w n : R3) :=
  inner ℝ ((x i).2-w) n * q (s+1) t (attachParticle d x i w n)

theorem TreeMeas.fluxMeas (hf : TreeMeas q) (d : ℝ)
    (i : Fin s) (hr : Measurable r) (hx : Measurable x) (hw : Measurable w) (hn : Measurable n) :
    Measurable (fun a => traceFlux q d (r a) (x a) i (w a) (n a)) :=
  (branchDotMeas (((measurable_pi_apply i).comp hx).snd.sub hw) hn).mul
    ((hf (s+1)).comp (hr.prodMk (attachMeas d i hx hw hn)))

theorem TreeMeas.absFluxMeas (hf : TreeMeas q) (d : ℝ)
    (i : Fin s) (hr : Measurable r) (hx : Measurable x) (hw : Measurable w) :
    Measurable (fun a => ∫ n, |inner ℝ ((x a i).2-w a) n| *
      |q (s+1) (r a) (attachParticle d (x a) i (w a) n)| ∂surface) := by
  have hh : Measurable (fun z : X × R3 => |traceFlux q d (r z.1) (x z.1) i (w z.1) z.2|) :=
    (hf.fluxMeas d i (hr.comp measurable_fst) (hx.comp measurable_fst)
      (hw.comp measurable_fst) measurable_snd).abs
  simp only [traceFlux,abs_mul] at hh
  exact (hh.stronglyMeasurable.integral_prod_right' (ν := surface)).measurable

theorem TreeMeas.absBranchMeas (hf : TreeMeas q) (d : ℝ)
    (i : Fin s) (hr : Measurable r) (hx : Measurable x) :
    Measurable (fun a => branchIntegral d (q (s+1) (r a)) (x a) i) :=
  ((hf.absFluxMeas d i (hr.comp measurable_fst) (hx.comp measurable_fst)
    measurable_snd).stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

theorem TreeMeas.signedMeas (hq : TreeMeas q) (d : ℝ) (hr : Measurable r) (hx : Measurable x) :
    Measurable (fun a => ∑ i, signedBranch d (q (s+1) (r a)) (x a) i) := by
  apply Finset.measurable_fun_sum
  intro i _
  have hg : Measurable (fun z : (X × R3) × R3 =>
      traceFlux q d (r z.1.1) (x z.1.1) i z.1.2 z.2) :=
    hq.fluxMeas d i (hr.comp measurable_fst.fst) (hx.comp measurable_fst.fst)
      measurable_fst.snd measurable_snd
  exact ((hg.stronglyMeasurable.integral_prod_right' (ν := surface)).integral_prod_right'
      (ν := volume)).measurable

theorem closedTraceMeas (d : ℝ) (s : ℕ) : MeasurableSet (closedTuple d s) := by
  change MeasurableSet {x : GasTuple s | ∀ i j, i ≠ j → d ≤ ‖(x i).1-(x j).1‖}
  simp only [setOf_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun _ => measurableSet_le measurable_const (by fun_prop)

theorem TreeMeas.step (hp : TreeMeas p) (hq : TreeMeas q) (d : ℝ) :
    TreeMeas (traceStep d p q) := by
  intro s
  have hm : Measurable (fun z : (ℝ × GasTuple s) × ℝ =>
      ∑ i, signedBranch d (q (s+1) z.2) (traceBack d (z.1.1-z.2) z.1.2) i) :=
    hq.signedMeas d measurable_snd (traceBackMeas d (measurable_fst.fst.sub measurable_snd) measurable_fst.snd)
  have hi := hm.indicator ((measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_le measurable_snd measurable_fst.fst) :
    MeasurableSet {z : (ℝ × GasTuple s) × ℝ | z.2 ∈ Ioc 0 z.1.1})
  have hh := (hi.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  unfold Function.uncurry traceStep fluxAlong
  simp_rw [← integral_indicator measurableSet_Ioc]
  refine Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const)
    ((hp s).comp (measurable_const.prodMk measurable_snd)) ?_
  refine Measurable.ite (measurable_snd (closedTraceMeas d s)) ?_ measurable_const
  exact ((hp s).comp (measurable_const.prodMk (traceBackMeas d measurable_fst measurable_snd))).add hh
end P23081
