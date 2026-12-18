import ImpactPatch
open MeasureTheory Real Set
namespace P23081
variable {k s : ℕ} {h : R3 → ℝ} {T e A B d : ℝ} {f : GasField}

noncomputable def atImpact (r : ℝ) (y : GasTuple k) : GasTuple k :=
  fun j => travel 0 r (y j)

theorem impactCancel (r : ℝ) (y : GasTuple k) : atImpact r (toIntercept r y) = y := by
  funext j
  simp [atImpact,toIntercept,travel,back]

noncomputable def impactTrace (f : GasField) (d : ℝ) (x : ℝ → GasTuple s) (i : Fin s)
    (p : ImpactData k) :=
  joinWeight (incomingWeight f d p.2.2.1)
    (attachParticle d (x p.2.2.1) i p.2.1 p.2.2.2,atImpact p.2.2.1 p.1)

theorem impactTraceEq (hd : 0 < d) (f : GasField) (x : ℝ → GasTuple s) (i : Fin s)
    (j : Fin (k+1)) (y : GasTuple k) (w : R3) (r : ℝ) (n : R3) :
    impactTrace f d x i (toIntercept r y,w,r,n) = partnerTrace f d r (x r) i w n j y := by
  simp only [impactTrace,impactCancel]
  exact partnerWeight (incomingSymmetric hd f r) (parentAtHit (x r) i w n) y j
    (partnerAtHit d (x r) i w n)

theorem CloudWindow.impactTraceMeas (hw : CloudWindow h T e A B f) (hd : 0 < d)
    {x : ℝ → GasTuple s} (hx : Measurable x) (i : Fin s) :
    Measurable (impactTrace (k := k) f d x i) := by
  have ha : Measurable (fun p : ImpactData k =>
      attachParticle d (x p.2.2.1) i p.2.1 p.2.2.2) :=
    attachMeas d i (hx.comp measurable_snd.snd.fst) measurable_snd.fst measurable_snd.snd.snd
  have hb : Measurable (fun p : ImpactData k => atImpact p.2.2.1 p.1) := by
    unfold atImpact travel back
    fun_prop
  have hj := (tupleSplit (tupleOrder (s+1) k)).symm.measurable.comp (ha.prodMk hb)
  exact (hw.incomingMeas hd (k+(s+1))).comp
    (((unpackMeas _).comp hj).prodMk measurable_snd.snd.fst)
end P23081
