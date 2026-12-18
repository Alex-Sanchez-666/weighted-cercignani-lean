import LandauTrim
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

def inbound (a : Frame d) := state a.1 a.2.1.val a.2.2

@[fun_prop] lemma inbound_meas : Measurable (inbound (d:=d)) := by
  unfold inbound state; fun_prop

lemma inlet [NeZero d] : MeasurePreserving inbound (frames d) volume := by
  refine ⟨inbound_meas,?_⟩
  refine Measure.ext_of_lintegral _ fun f hm => ?_
  have hg := hm.comp (inbound_meas (d:=d))
  rw [lintegral_map hm inbound_meas]
  refine Eq.trans (lintegral_prod _ hg.aemeasurable) ?_
  refine Eq.trans ?_ (phase_lintegral hm).symm
  refine lintegral_congr fun v => lintegral_prod _
    (hg.comp (f:=fun r => (v,r)) (measurable_const.prodMk measurable_id)).aemeasurable

lemma inlet_ae [NeZero d] {P : Phase d → Prop} (h : ∀ᵐ p, P p) :
    ∀ᵐ v : Vel d, ∀ᵐ r ∂rays d, ∀ᵐ k ∂surf d, P (state v r.val k) := by
  have h' := Measure.ae_ae_of_ae_prod ((inlet (d:=d)).quasiMeasurePreserving.ae h)
  exact h'.mono fun _ hx => Measure.ae_ae_of_ae_prod hx

lemma off_diag [NeZero d] : ∀ᵐ p : Phase d, 0 < radius p := by
  rw [← (inlet (d:=d)).map_eq]
  apply (ae_map_iff inbound_meas.aemeasurable
    (measurableSet_lt measurable_const radius_cont.measurable)).mpr
  exact Eventually.of_forall fun a => by rw [inbound,radius_state]; exact a.2.1.property

end P23081.V3

