import ClearChild
open MeasureTheory Real Set Filter
open scoped Classical
namespace P23081
variable {s : ℕ} {d t M : ℝ} {p q : TreeField}
variable {x : GasTuple s} {Y : ℝ → GasTuple s} {L : Set (GasTuple s)} {i : Fin s} {w : R3}
variable {h : R3 → ℝ} {T e A B : ℝ} {f : GasField}

variable {v n : R3} {r : ℝ}
variable {ρ η : ℝ} {j : Fin s}
open Metric

def narrowBand (v : R3) (c η : ℝ) := {w : R3 | |inner ℝ w v-c| ≤ η}
def ballBand (R : ℝ) (v : R3) (c η : ℝ) := closedBall (0:R3) R ∩ narrowBand v c η

theorem narrowMeas (v : R3) (c η : ℝ) : MeasurableSet (narrowBand v c η) :=
  measurableSet_le ((branchDotMeas measurable_id measurable_const).sub measurable_const).abs
    measurable_const

theorem ballBandMeas (R : ℝ) (v : R3) (c η : ℝ) : MeasurableSet (ballBand R v c η) :=
  measurableSet_closedBall.inter (narrowMeas v c η)

theorem slabVolume (hv : ‖v‖ = 1) (R c η : ℝ) :
    volume (ballBand R v c η) ≤ ENNReal.ofReal (2*η) * volume (closedBall (0:R3) (R+1)) := by
  let E := {p : ℝ × R3 | p.2 + p.1 • v ∈ ballBand R v c η}
  let μ := volume.restrict (Ioc (0:ℝ) 1)
  have hm : MeasurableSet E :=
    (measurable_snd.add (measurable_fst.smul measurable_const)) (ballBandMeas R v c η)
  have he : (μ.prod volume) E = volume (ballBand R v c η) := by
    rw [Measure.prod_apply hm]
    have hh (a : ℝ) : volume (Prod.mk a ⁻¹' E) = volume (ballBand R v c η) :=
      measure_preimage_add_right volume (a • v) (ballBand R v c η)
    simp_rw [hh]
    simp [lintegral_const,μ,volume_Ioc]
  rw [← he,Measure.prod_apply_symm hm,← setLIntegral_const,← lintegral_indicator measurableSet_closedBall]
  apply lintegral_mono
  intro z
  let S := (fun a : ℝ => (a,z)) ⁻¹' E
  change μ S ≤ _
  have hs : MeasurableSet S := (measurable_id.prodMk measurable_const) hm
  rw [Measure.restrict_apply hs]
  by_cases hz : z ∈ closedBall (0:R3) (R+1)
  · rw [indicator_of_mem hz]
    have hh : S ∩ Ioc 0 1 ⊆ Icc (c-inner ℝ z v-η) (c-inner ℝ z v+η) := by
      intro a ha
      have hi : |inner ℝ (z + a • v) v-c| ≤ η := ha.1.2
      rw [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,hv] at hi
      constructor <;> linarith [abs_le.mp hi]
    exact (measure_mono hh).trans_eq (by rw [volume_Icc]; congr 1; ring)
  have hh : S ∩ Ioc 0 1 = ∅ := by
    apply eq_empty_of_forall_notMem
    intro a ha
    have hu : ‖z+a • v‖ ≤ R := by simpa [mem_closedBall] using
      (show z+a • v ∈ closedBall (0:R3) R from ha.1.1)
    apply hz
    rw [mem_closedBall,dist_zero_right]
    have h := norm_sub_le (z+a • v) (a • v)
    rw [add_sub_cancel_right,norm_smul,hv,mul_one,Real.norm_eq_abs,abs_of_pos ha.2.1] at h
    linarith [ha.2.2]
  simp [hh]
end P23081
