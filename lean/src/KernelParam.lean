import Advance
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {X : Type*} [MeasurableSpace X] {k : X → Dir d} {r L : X → ℝ}
  {b : X → ℝ → ℝ}

lemma param_steps {θ : X → ℝ} (hL : Measurable L) (hr : Measurable r) (ht : Measurable θ) :
    Measurable (fun x => steps (L x) (r x) (θ x)) := by
  have h : Monotone (fun x : ℝ => ⌈x⌉₊) := fun _ _ h => Nat.ceil_mono h
  exact h.measurable.comp (hL.div (hr.mul ht))

lemma param_arrive {σ : X → Dir d} (hL : Measurable L) (hr : Measurable r)
    (hk : Measurable k) (hs : Measurable σ) :
    Measurable (fun x => arrive (L x) (r x) (k x) (σ x)) := by
  have h : Measurable (fun t : ℕ × Pair d => pt t.1 t.2) :=
    measurable_from_prod_countable_right fun n => (pt_cont n).measurable
  exact h.comp ((param_steps hL hr (arc_cont.measurable.comp (hk.prodMk hs))).prodMk (hk.prodMk hs))

lemma param_draw {θ : X → ℝ} (hb : Measurable (uncurry b)) (hr : Measurable r)
    (ht : Measurable θ) : Measurable (fun x => draw (b x) (r x) (θ x)) := by
  have hw : Measurable (fun x => cost (r x) (θ x)) := by unfold cost; fun_prop
  have hz : Measurable (fun x => ENNReal.ofReal (b x (θ x))) :=
    (hb.comp (measurable_id.prodMk ht)).ennreal_ofReal
  apply hw.mul
  exact Measurable.ite (ht front_meas) hz measurable_const

lemma param_int {F : X → Dir d → ℝ≥0∞}
    (hb : Measurable (uncurry b)) (hL : Measurable L) (hr : Measurable r)
    (hk : Measurable k) (hF : Measurable (uncurry F)) :
    Measurable (fun x => ∫⁻ σ, F x σ ∂advance (b x) (L x) (r x) (k x)) := by
  have h₁ (x : X) : Measurable (b x) := hb.comp (measurable_const.prodMk measurable_id)
  have h₂ (x : X) : Measurable (F x) := hF.comp (measurable_const.prodMk measurable_id)
  simp_rw [fun x => advance_int (L:=L x) (r:=r x) (h₁ x) (k x) (h₂ x)]
  have hw : Measurable (fun p : X × Dir d =>
      draw (b p.1) (r p.1) (arc (k p.1,p.2))) :=
    param_draw (b:=fun p : X × Dir d => b p.1)
      (hb.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
      (hr.comp measurable_fst) (arc_cont.measurable.comp ((hk.comp measurable_fst).prodMk measurable_snd))
  refine hw.lintegral_prod_right'.inv.mul ?_
  apply Measurable.lintegral_prod_right
  exact hw.mul (hF.comp (measurable_fst.prodMk (param_arrive (hL.comp measurable_fst)
    (hr.comp measurable_fst) (hk.comp measurable_fst) measurable_snd)))

theorem param_advance (hb : Measurable (uncurry b)) (hL : Measurable L) (hr : Measurable r)
    (hk : Measurable k) : Measurable (fun x => advance (b x) (L x) (r x) (k x)) := by
  rw [Measure.measurable_measure]
  intro s hs
  have h := param_int (F:=fun _ σ => s.indicator (fun _ => 1) σ) hb hL hr hk
    ((measurable_const.indicator hs).comp measurable_snd)
  simpa only [lintegral_indicator hs,setLIntegral_one] using h

end P23081.V3

