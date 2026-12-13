import IncomingSeries
open MeasureTheory Real Set Filter
namespace P23081
variable {h : R3 → ℝ} {T e A B d : ℝ} {f : GasField} {s : ℕ}
variable {X : Type*} [MeasurableSpace X] {x : X → GasTuple s} {w n : X → R3} {r : X → ℝ}

theorem branchDotMeas (hw : Measurable w) (hn : Measurable n) :
    Measurable (fun a => inner ℝ (w a) (n a)) :=
  (show Continuous (fun z : R3 × R3 => inner ℝ z.1 z.2) by fun_prop).measurable.comp (hw.prodMk hn)

theorem attachMeas (d : ℝ) (i : Fin s) (hx : Measurable x) (hw : Measurable w)
    (hn : Measurable n) : Measurable (fun a => attachParticle d (x a) i (w a) (n a)) := by
  have hv := ((measurable_pi_apply i).comp hx).snd
  have ha : Measurable (fun a => backwardKick (x a i).2 (w a) (n a)) := by
    unfold backwardKick kick
    apply Measurable.ite (measurableSet_lt measurable_const (branchDotMeas (hv.sub hw) hn))
    · exact (branchDotMeas (hv.sub hw) hn).smul hn
    exact measurable_const
  apply measurable_pi_lambda
  intro j
  cases j using Fin.cases with
  | zero =>
    simp only [attachParticle,Fin.cons_zero]
    exact ((((measurable_pi_apply i).comp hx).fst.sub (hn.const_smul d))).prodMk (hw.add ha)
  | succ j =>
    simp only [attachParticle,Fin.cons_succ]
    have hj := (measurable_pi_apply j).comp hx
    apply hj.fst.prodMk
    apply hj.snd.sub
    by_cases hji : j = i
    · simp only [hji,if_true]; exact ha
    simp only [if_neg hji]; exact measurable_const

noncomputable def inFlux (f : GasField) (d t : ℝ) (x : GasTuple s) (i : Fin s) (w n : R3) :=
  inner ℝ ((x i).2-w) n * incomingSeries f d (s+1) t (attachParticle d x i w n)

theorem CloudWindow.fluxMeas (hf : CloudWindow h T e A B f) (hd : 0 < d)
    (i : Fin s) (hr : Measurable r) (hx : Measurable x) (hw : Measurable w) (hn : Measurable n) :
    Measurable (fun a => inFlux f d (r a) (x a) i (w a) (n a)) :=
  (branchDotMeas (((measurable_pi_apply i).comp hx).snd.sub hw) hn).mul
    ((hf.incomingJoint hd (s+1)).comp (hr.prodMk (attachMeas d i hx hw hn)))

theorem CloudWindow.absFluxMeas (hf : CloudWindow h T e A B f) (hd : 0 < d)
    (i : Fin s) (hr : Measurable r) (hx : Measurable x) (hw : Measurable w) :
    Measurable (fun a => ∫ n, |inner ℝ ((x a i).2-w a) n| *
      |incomingSeries f d (s+1) (r a) (attachParticle d (x a) i (w a) n)| ∂surface) := by
  have hh : Measurable (fun z : X × R3 => |inFlux f d (r z.1) (x z.1) i (w z.1) z.2|) :=
    (hf.fluxMeas hd i (hr.comp measurable_fst) (hx.comp measurable_fst)
      (hw.comp measurable_fst) measurable_snd).abs
  simp only [inFlux,abs_mul] at hh
  exact (hh.stronglyMeasurable.integral_prod_right' (ν := surface)).measurable

theorem CloudWindow.absBranchMeas (hf : CloudWindow h T e A B f) (hd : 0 < d)
    (i : Fin s) (hr : Measurable r) (hx : Measurable x) :
    Measurable (fun a => branchIntegral d (incomingSeries f d (s+1) (r a)) (x a) i) :=
  ((hf.absFluxMeas hd i (hr.comp measurable_fst) (hx.comp measurable_fst)
    measurable_snd).stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
end P23081
