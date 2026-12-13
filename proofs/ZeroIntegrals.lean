import ZeroHierarchy
open MeasureTheory Real Set Filter
open scoped Classical
namespace P23081
variable {s : ℕ} {d t M : ℝ} {p q : TreeField}
variable {x : GasTuple s} {Y : ℝ → GasTuple s} {L : Set (GasTuple s)} {i : Fin s} {w : R3}
variable {h : R3 → ℝ} {T e A B : ℝ} {f : GasField}

variable {v n : R3} {r : ℝ}
theorem CloudWindow.zeroAngleInt (hw : CloudWindow h T e A B f) (ht : t ∈ Icc 0 T)
    (x : GasTuple s) (i : Fin s) (w : R3) :
    Integrable (traceFlux (productField f) 0 t x i w) surface := by
  have hm : Measurable (f t (x i).1) :=
    (hw.mild.sectionMeas t).comp (f := fun v => ((x i).1,v)) (measurable_const.prodMk measurable_id)
  have hh := impactTermEq hm (x i).2 w
  have hi := hh.1.mpr (gasAngleInt hw.mild.control hw.mild.control hw.time.small ht (x i).1 (x i).2 w)
  change Integrable (fun n => inner ℝ ((x i).2-w) n * tupleDensity f t (attachParticle 0 x i w n)) surface
  simp_rw [attachZeroProduct,← mul_assoc (inner ℝ ((x i).2-w) _) (_ * _) (otherFactors f t x i),branchZeroPoint]
  exact (hi.add ((surfaceLinearInt _).mul_const _)).mul_const _

theorem CloudWindow.zeroVelocityInt (hw : CloudWindow h T e A B f) (ht : t ∈ Icc 0 T)
    (x : GasTuple s) (i : Fin s) :
    Integrable (fun w => ∫ n, traceFlux (productField f) 0 t x i w n ∂surface) := by
  simp only [traceFlux,productField,hw.zeroAngle ht]
  exact (partnerInt hw.mild.control hw.mild.control hw.time.small ht (x i).1 (x i).2).mul_const _

def FreeSegment (d t : ℝ) (x : GasTuple s) :=
  ∀ r ∈ Ioo 0 t, freeTrack t x r ∈ permitted d s

theorem FreeSegment.route (hx : FreeSegment d t x) (hr : r ∈ Ico 0 t) :
    phaseRoute d r (freeTrack t x r) t x := by
  have he (u : ℝ) : drift (phasePos (freeTrack t x r)) (phaseVel (freeTrack t x r)) u =
      phasePos (freeTrack t x (u+r)) := by
    funext i
    simp only [drift,phasePos,phaseVel,freeTrack,back]
    module
  have hc : ClearLeg d r t (phasePos (freeTrack t x r)) (phaseVel (freeTrack t x r)) := by
    refine ⟨hr.2,fun u hu => ?_⟩
    rw [he]
    exact hx _ ⟨by linarith [hr.1,hu.1],by linarith [hu.2]⟩
  have hh := Route.leg hc
  rw [he,sub_add_cancel,freeTrackEnd] at hh
  exact hh

theorem FreeSegment.track (hx : FreeSegment d t x) (hd : 0 < d) (ht : 0 < t)
    (hy : DeepTrack d t x Y L) :
    Y 0 = freeTrack t x 0 ∧ Y =ᵐ[volume.restrict (Ioc 0 t)] freeTrack t x := by
  obtain ⟨hz,ha⟩ := hy.segments.traceEq hd ht
  refine ⟨hz.symm.trans (by simpa using traceBackRoute hd (hx.route ⟨le_rfl,ht⟩)),?_⟩
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc] at ha ⊢
  filter_upwards [ha,ae_restrict_mem measurableSet_Ioo] with r hr hu
  exact hr.symm.trans (traceBackRoute hd (hx.route ⟨hu.1.le,hu.2⟩))
end P23081
