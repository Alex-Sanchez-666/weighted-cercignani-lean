import EndpointPair
open MeasureTheory Real Set
namespace P23081
variable {s k : ℕ} {d t : ℝ} {X : ℝ → GasTuple s} {h : R3 → ℝ} {T e A B : ℝ} {f : GasField}

noncomputable def endpointWeight (f : GasField) (d : ℝ) (X : ℝ → GasTuple s) (t : ℝ)
    (p : GasTuple k) :=
  incomingWeight f d t (packSector (k+s) (joinedLine X t p))

theorem endpointZero (f : GasField) (d : ℝ) (X : ℝ → GasTuple s) (p : GasTuple k) :
    endpointWeight f d X 0 p = startWeight f d (packSector _ (joinedLine X 0 p)) := by
  simp [endpointWeight,incomingWeight]

theorem CloudWindow.endpointMeas (hw : CloudWindow h T e A B f) (hd : 0 < d)
    (X : ℝ → GasTuple s) (t : ℝ) (k : ℕ) : Measurable (endpointWeight f d X t (k := k)) := by
  have hm : Measurable (fun y : GasTuple k => tupleJoin (X t,y)) :=
    (tupleSplit (tupleOrder s k)).symm.measurable.comp (measurable_const.prodMk measurable_id)
  have ht : Measurable (atImpact t (k := k)) := by unfold atImpact travel back; fun_prop
  exact (hw.incomingMeas hd _).comp
    (((unpackMeas _).comp (hm.comp ht)).prodMk measurable_const)

theorem CloudWindow.endpointMass (hw : CloudWindow h T e A B f) (hd : 0 < d)
    (X : ℝ → GasTuple s) (t : ℝ) (k : ℕ) :
    (∫⁻ p : GasTuple k, endpointWeight f d X t p) =
      sliceMass (incomingWeight f d t) k (X t) := by
  rw [← (toInterceptVolume t k).lintegral_comp (hw.endpointMeas hd X t k)]
  simp only [endpointWeight,joinedLine,impactCancel,sliceMass,joinWeight]

theorem PartialPair.balance {R : GasTuple k → GasTuple k → Prop} (hm : PartialPair d R)
    (hd : 0 < d) {g u : GasTuple k → ENNReal} (hu : Measurable u)
    (he : ∀ p q, R p q → u q = g p) :
    (∫⁻ q in {q | ∃ p, R p q}, u q) = ∫⁻ p in {p | ∃ q, R p q}, g p := by
  obtain ⟨F,G,hfg,hh⟩ := hm.pairing.maps hd (hm.source hd) (hm.target hd)
  exact hfg.balance hd hu (fun p hp => he _ _ (hh p hp))

theorem CloudWindow.uncutBalance (hw : CloudWindow h T e A B f) (hd : 0 < d)
    (hx : Measurable X) (t : ℝ) (k : ℕ) :
    (∫⁻ q : GasTuple k in {q | ∃ p, uncutEvent d X t p q}, endpointWeight f d X t q) =
      ∫⁻ p in {p | ∃ q : GasTuple k, uncutEvent d X t p q}, endpointWeight f d X 0 p := by
  apply (uncutPair hd hx t).balance hd (hw.endpointMeas hd X t k)
  intro p q h
  rw [endpointZero]
  exact (InternalRoute.route h).incoming hd f
end P23081
