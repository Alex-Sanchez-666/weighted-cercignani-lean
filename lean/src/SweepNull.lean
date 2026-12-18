import SweepInverse
open MeasureTheory Real Set Filter
namespace P23081
variable {s : ℕ} {d : ℝ}

def sweepException (d : ℝ) (i : Fin s) :=
  ⋃ b : Bool, sweepDecode d i b '' ({z | ¬RegularRay d z} ∩ {z | transverse d i.succ 0 z})

theorem sweepExceptionNull (hd : 0 < d) (i : Fin s) :
    (volume : Measure (GasTuple (s+1))) (sweepException d i) = 0 := by
  haveI : (volume : Measure GasState).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure R3) (volume : Measure R3)
  haveI : (sample (volume : Measure GasState) (s+1)).IsAddHaarMeasure :=
    Measure.pi.isAddHaarMeasure (fun _ : Fin (s+1) => (volume : Measure GasState))
  change sample (volume : Measure GasState) (s+1) _ = 0
  apply measure_iUnion_null
  intro b
  exact addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero _
    (fun _ hz => (sweepDiff hz.2 b).differentiableWithinAt)
    (measure_mono_null inter_subset_left (ae_iff.mp (regularRayAE hd (s+1))))

theorem sweepExceptionAE (hd : 0 < d) (i : Fin s) :
    ∀ᵐ x : GasTuple s, ∀ᵐ w : R3, ∀ᵐ v : R3,
      Fin.cons (α := fun _ => GasState) (v,w) x ∉ sweepException d i := by
  have ha : ∀ᵐ z : GasTuple (s+1), z ∉ sweepException d i := by
    rw [ae_iff]; simpa using sweepExceptionNull hd i
  haveI : SigmaFinite (Measure.pi (fun _ : Fin s => (volume : Measure GasState))) := tupleSigma s
  have hb := (measurePreserving_piFinSuccAbove (fun _ : Fin (s+1) =>
    (volume : Measure GasState)) 0).symm
  have hc := Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae
    (hb.quasiMeasurePreserving.ae ha))
  filter_upwards [hc] with x hx
  have hh : ∀ᵐ p ∂(volume : Measure R3).prod (volume : Measure R3),
      Fin.cons (α := fun _ => GasState) p x ∉ sweepException d i := by
    simpa [MeasurableEquiv.piFinSuccAbove] using hx
  exact Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hh)
end P23081
