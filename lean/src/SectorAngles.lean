import SectorTerms
open MeasureTheory Real Set Filter
namespace P23081
variable {h : R3 → ℝ} {T e A B d t : ℝ} {f : GasField} {s : ℕ}
variable {X : Type*} [MeasurableSpace X] {x : X → GasTuple s} {w n : X → R3} {r : X → ℝ}

theorem CloudWindow.sectorFluxMeas (hf : CloudWindow h T e A B f) (hd : 0 < d)
    (k : ℕ) (i : Fin s) (hr : Measurable r) (hx : Measurable x)
    (hw : Measurable w) (hn : Measurable n) :
    Measurable (fun a => sectorFlux f d k (r a) (x a) i (w a) (n a)) :=
  (branchDotMeas (((measurable_pi_apply i).comp hx).snd.sub hw) hn).mul
    ((hf.fluxTermJoint hd (s+1) k).comp (hr.prodMk (attachMeas d i hx hw hn)))

theorem CloudWindow.sectorAngleMeas (hf : CloudWindow h T e A B f) (hd : 0 < d)
    (k : ℕ) (i : Fin s) (hr : Measurable r) (hx : Measurable x) (hw : Measurable w)
    {g : ℝ → ℝ} (hg : Measurable g) :
    Measurable (fun a => ∫ n, g (sectorFlux f d k (r a) (x a) i (w a) n) ∂surface) := by
  have hh := hg.comp (hf.sectorFluxMeas hd k i (hr.comp measurable_fst) (hx.comp measurable_fst)
    (hw.comp measurable_fst) measurable_snd)
  exact (hh.stronglyMeasurable.integral_prod_right' (ν := surface)).measurable

theorem CloudWindow.sectorBranchMeas (hf : CloudWindow h T e A B f) (hd : 0 < d)
    (k : ℕ) (i : Fin s) (hr : Measurable r) (hx : Measurable x) {g : ℝ → ℝ} (hg : Measurable g) :
    Measurable (fun a => ∫ w, ∫ n, g (sectorFlux f d k (r a) (x a) i w n) ∂surface) :=
  ((hf.sectorAngleMeas hd k i (hr.comp measurable_fst) (hx.comp measurable_fst)
    measurable_snd hg).stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

theorem CloudWindow.sectorAnglePair (hf : CloudWindow h T e A B f) (hd : 0 < d)
    (ht : t ∈ Icc 0 treeWindow) (x : GasTuple s) (i : Fin s) (w : R3) :
    PairedSeries (fun k => ∫ n, sectorFlux f d k t x i w n ∂surface)
      (fun k => ∫ n, |sectorFlux f d k t x i w n| ∂surface)
      (∫ n, inFlux f d t x i w n ∂surface) (∫ n, |inFlux f d t x i w n| ∂surface) := by
  have hm (k) : Measurable (sectorFlux f d k t x i w) :=
    hf.sectorFluxMeas hd k i measurable_const measurable_const measurable_const measurable_id
  exact PairedSeries.integral (Eventually.of_forall fun n => hf.fluxPair hd t x i w n)
    hm (fun k => (hm k).abs) (hf.fluxAngleInt hd ht x i w).abs
end P23081
