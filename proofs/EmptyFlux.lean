import AttachmentFailure
open MeasureTheory Real Set Filter
namespace P23081
variable {h : R3 → ℝ} {T e A B d t : ℝ} {f : GasField}

theorem CloudWindow.emptyIncoming (hw : CloudWindow h T e A B f) (hp : GasProfile h)
    (hd : 0 < d) (ht : 0 ≤ t) (x : GasTuple 0) :
    incomingSeries f d 0 t x = 1 := by
  have hh := hw.physicalMass hp hd ht 0
  rw [← integral_congr_ae (incomingSeriesAE hd ht f 0)] at hh
  have he : incomingSeries f d 0 t = fun _ => incomingSeries f d 0 t x :=
    funext fun y => congrArg (incomingSeries f d 0 t) (Subsingleton.elim y x)
  have hu : (volume : Measure (GasTuple 0)) univ = 1 := by
    change Measure.pi (fun _ : Fin 0 => (volume : Measure GasState)) univ = _
    rw [Measure.pi_univ]
    simp
  rw [he,integral_const,Measure.real,hu,ENNReal.toReal_one,one_smul] at hh
  simpa using hh
end P23081
