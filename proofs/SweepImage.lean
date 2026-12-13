import AttachmentGeneric
open MeasureTheory Real Set Filter
namespace P23081
variable {s : ℕ} {d : ℝ}

def sweepImage (d : ℝ) (S : Set (GasTuple (s+1))) (i : Fin s) :=
  ⋃ b : Bool, sweepDecode d i b '' (S ∩ {z | transverse d i.succ 0 z})

theorem sweepImageNull {S : Set (GasTuple (s+1))} (hs : volume S = 0) (d : ℝ) (i : Fin s) :
    (volume : Measure (GasTuple (s+1))) (sweepImage d S i) = 0 := by
  haveI : (volume : Measure GasState).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure R3) (volume : Measure R3)
  haveI : (sample (volume : Measure GasState) (s+1)).IsAddHaarMeasure :=
    Measure.pi.isAddHaarMeasure (fun _ : Fin (s+1) => (volume : Measure GasState))
  change sample (volume : Measure GasState) (s+1) _ = 0
  apply measure_iUnion_null
  intro b
  exact addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero _
    (fun _ hz => (sweepDiff hz.2 b).differentiableWithinAt)
    (measure_mono_null inter_subset_left hs)

theorem sweepImageAE {S : Set (GasTuple (s+1))} (hs : volume S = 0) (d : ℝ) (i : Fin s) :
    ∀ᵐ x : GasTuple s, ∀ᵐ w : R3, ∀ᵐ v : R3,
      Fin.cons (α := fun _ => GasState) (v,w) x ∉ sweepImage d S i := by
  have ha : ∀ᵐ z : GasTuple (s+1), z ∉ sweepImage d S i := by
    rw [ae_iff]; simpa using sweepImageNull hs d i
  haveI : SigmaFinite (Measure.pi (fun _ : Fin s => (volume : Measure GasState))) := tupleSigma s
  have hb := (measurePreserving_piFinSuccAbove (fun _ : Fin (s+1) =>
    (volume : Measure GasState)) 0).symm
  have hc := Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae
    (hb.quasiMeasurePreserving.ae ha))
  filter_upwards [hc] with x hx
  have hh : ∀ᵐ p ∂(volume : Measure R3).prod (volume : Measure R3),
      Fin.cons (α := fun _ => GasState) p x ∉ sweepImage d S i := by
    simpa [MeasurableEquiv.piFinSuccAbove] using hx
  exact Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hh)

def childOK (d : ℝ) (S : Set (GasTuple (s+1))) (x : GasTuple s) :=
  x ∈ permitted d s → ∀ i : Fin s, ∀ᵐ w : R3, ∀ᵐ n ∂surface,
    cleanNormal d x i w n → attachParticle d x i w n ∈ closedTuple d (s+1) →
      ∃ r : ℝ, sweepRay r (attachParticle d x i w n) ∉ S

theorem childOKae {S : Set (GasTuple (s+1))} (hs : volume S = 0) (hd : 0 < d) :
    ∀ᵐ x : GasTuple s, childOK d S x := by
  filter_upwards [ae_all_iff.mpr (fun i : Fin s => sweepImageAE hs d i)] with x hx
  intro hp i
  filter_upwards [hx i] with w hw
  obtain ⟨r,_,hr⟩ := radialAvoid hw
  filter_upwards [hr] with n hn
  intro hc ho
  obtain ⟨ht,b,he⟩ := sweepInverse hd hp hc ho r
  exact ⟨r,fun h => hn (mem_iUnion.mpr ⟨b,_,⟨h,ht⟩,he⟩)⟩
end P23081
