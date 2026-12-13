import EndpointMass
open MeasureTheory Real Set
namespace P23081
variable {s k : ℕ} {b : Bool} {d t : ℝ} {X : ℝ → GasTuple s}
    {h : R3 → ℝ} {T e A B : ℝ} {f : GasField} {hd : 0 < d}

theorem CloudWindow.trimIntegral (hw : CloudWindow h T e A B f) (hd : 0 < d)
    (hx : Measurable X) (P : ContactPatch s k b)
    {E : Set (GasTuple (k+1))} (hm : MeasurableSet E) (he : E ⊆ P.region d) :
    ∃ g : GasTuple (k+1) → ENNReal, Measurable g ∧
      (∀ p ∈ E, ∀ z ∈ P.D, p = impactMap P.a P.v d P.j z → g p = impactTrace f d X P.i z) ∧
      (∫⁻ p in E, g p) = (P.trim d hm).flux f d X := by
  obtain ⟨g,hg,eg,ig⟩ := hw.impactFlux hd hx P.i P.j P.a P.v (P.trim d hm).valid
  refine ⟨g,hg,?_,?_⟩
  · rintro _ hp z hz rfl
    exact eg z ⟨hz,hp⟩
  have hh : (P.trim d hm).region d = E := by
    rw [P.regionTrim,inter_eq_self_of_subset_right he]
  exact (congrArg (fun S => ∫⁻ p in S, g p) hh.symm).trans ig

theorem CloudWindow.firstBalance (hw : CloudWindow h T e A B f) (hx : Measurable X)
    {Q : ContactPatch s k false} (hq : Q.onTrack hd X) :
    (Q.trim d ((firstPair hx hq).target hd)).flux f d X =
      ∫⁻ p in {p | ∃ q, firstEvent hd X Q p q}, endpointWeight f d X 0 p := by
  obtain ⟨g,hg,eg,ig⟩ := hw.trimIntegral hd hx Q ((firstPair hx hq).target hd)
    (by rintro q ⟨p,hp⟩; exact hp.1)
  rw [← ig]
  apply (firstPair hx hq).balance hd hg
  intro p q h
  obtain ⟨w,n,y,hh,he,hs⟩ := hq.read h.1
  obtain ⟨hr,hn⟩ := Q.valid.regular _ _ _ _ hh
  have hv : inner ℝ ((X (Q.clock hd q) Q.i).2-w) n < 0 := by
    rw [hq _ h.1]
    exact Q.valid.side _ _ _ _ hh hr hn
  rw [eg q ⟨p,h⟩ _ hh he,impactTraceEq hd f X Q.i Q.j,endpointZero]
  apply mixedFromZero hd hv
  rw [← hs]
  exact InternalRoute.route h.2

theorem CloudWindow.lastBalance (hw : CloudWindow h T e A B f) (hx : Measurable X)
    {P : ContactPatch s k true} (hp : P.onTrack hd X) (t : ℝ) :
    (∫⁻ q in {q | ∃ p, lastEvent hd X t P p q}, endpointWeight f d X t q) =
      (P.trim d ((lastPair hx hp t).source hd)).flux f d X := by
  obtain ⟨g,hg,eg,ig⟩ := hw.trimIntegral hd hx P ((lastPair hx hp t).source hd)
    (by rintro p ⟨q,hq⟩; exact hq.1)
  rw [← ig]
  apply (lastPair hx hp t).balance hd (hw.endpointMeas hd X t _)
  intro p q h
  obtain ⟨w,n,y,hh,he,hs⟩ := hp.read h.1
  obtain ⟨hr,hn⟩ := P.valid.regular _ _ _ _ hh
  have hv : 0 < inner ℝ ((X (P.clock hd p) P.i).2-w) n := by
    rw [hp _ h.1]
    exact P.valid.side _ _ _ _ hh hr hn
  rw [eg p ⟨q,h⟩ _ hh he,impactTraceEq hd f X P.i P.j]
  apply mixedTransport hd hr hn hv
  · rw [← hs]; exact h.2.1
  rw [← hs]
  exact InternalRoute.route h.2.2
end P23081
