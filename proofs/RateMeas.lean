import RateBound
open MeasureTheory Real Set Filter
namespace P23081
variable {h : R3 → ℝ} {T e A B d t : ℝ} {f : GasField} {s : ℕ}
open scoped Classical
theorem CloudWindow.sliceJoint (hw : CloudWindow h T e A B f) (hd : 0 < d) (s n : ℕ) :
    Measurable (fun p : ℝ × GasTuple s => sliceMass (incomingWeight f d p.1) n p.2) := by
  have hm : Measurable (fun z : (ℝ × GasTuple s) × GasTuple n => tupleJoin (z.1.2,z.2)) :=
    (tupleSplit (tupleOrder s n)).symm.measurable.comp (measurable_fst.snd.prodMk measurable_snd)
  have hs : Measurable (fun x : GasTuple (n+s) => ((fun i : Fin (n+s) => (x i).1),(fun i : Fin (n+s) => (x i).2))) := by
    fun_prop
  exact ((hw.incomingMeas hd (n+s)).comp ((hs.comp hm).prodMk measurable_fst.fst)).lintegral_prod_right'
variable {X : Type*} [MeasurableSpace X] {x : X → GasTuple s} {w n : X → R3} {r : X → ℝ}
theorem CloudWindow.rateMeas (hf : CloudWindow h T e A B f) (hd : 0 < d)
    (k : ℕ) (b : Bool) (i : Fin s) (hr : Measurable r) (hx : Measurable x)
    (hw : Measurable w) (hn : Measurable n) :
    Measurable (fun a => flightRate f d k b (r a) (x a) i (w a) (n a)) := by
  have hm := branchDotMeas (((measurable_pi_apply i).comp hx).snd.sub hw) hn
  unfold flightRate
  refine Measurable.ite ?_ ((hm.abs.const_mul _).ennreal_ofReal.mul
    ((hf.sliceJoint hd (s+1) k).comp (hr.prodMk (attachMeas d i hx hw hn)))) measurable_const
  cases b
  · exact measurableSet_lt hm measurable_const
  · exact measurableSet_lt measurable_const hm

theorem CloudWindow.rateAngleMeas (hf : CloudWindow h T e A B f) (hd : 0 < d)
    (k : ℕ) (b : Bool) (i : Fin s) (hr : Measurable r) (hx : Measurable x) (hw : Measurable w) :
    Measurable (fun a => ∫⁻ n, flightRate f d k b (r a) (x a) i (w a) n ∂surface) :=
  (hf.rateMeas hd k b i (hr.comp measurable_fst) (hx.comp measurable_fst)
    (hw.comp measurable_fst) measurable_snd).lintegral_prod_right'

theorem CloudWindow.rateRowMeas (hf : CloudWindow h T e A B f) (hd : 0 < d)
    (k : ℕ) (b : Bool) (i : Fin s) {Y : ℝ → GasTuple s} (hy : Measurable Y) :
    Measurable (flightRow f d k b Y i) :=
  (hf.rateAngleMeas hd k b i measurable_fst (hy.comp measurable_fst)
    measurable_snd).lintegral_prod_right'
end P23081
