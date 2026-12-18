import AdjacentEvent
open MeasureTheory Real Set
namespace P23081
variable {s k : ℕ} {d : ℝ} {X : ℝ → GasTuple s} {P : ContactPatch s k true}
    {Q : ContactPatch s k false} {hd : 0 < d}

theorem adjacentPair (hx : Measurable X) (hp : P.onTrack hd X) (hq : Q.onTrack hd X) :
    PartialPair d (adjacentEvent hd X P Q) := by
  refine ⟨adjacentMeas hd hx P Q,fun _ _ h => h.2.2.2.hidden,?_,?_⟩
  · intro x y z h g
    obtain ⟨he,ha,hb⟩ := InternalRoute.nextUnique h.2.2.2 g.2.2.2 hd
      (hq.cross h.2.1) (hq.cross g.2.1)
    rw [he] at ha hb
    exact joinedRecover X _ _ _ ha hb
  intro x y z h g
  obtain ⟨he,ha,hb⟩ := InternalRoute.prevUnique h.2.2.2 g.2.2.2 hd
    (hp.cross h.1) (hp.cross g.1)
  rw [he] at ha hb
  exact joinedRecover X _ _ _ ha hb

theorem adjacentRelated (hp : P.onTrack hd X) (hq : Q.onTrack hd X) {p q : GasTuple (k+1)}
    (h : adjacentEvent hd X P Q p q) : P.related Q d X p q := by
  obtain ⟨ha,hb,hs,hr⟩ := h
  obtain ⟨w,n,y,h1,h2,h3⟩ := hp.read ha
  obtain ⟨u,m,z,h4,h5,h6⟩ := hq.read hb
  refine ⟨_,w,n,y,_,u,m,z,h1,h4,h2,h5,congrArg Prod.snd (hp _ ha),
    congrArg Prod.snd (hq _ hb),?_,?_⟩
  · rwa [← h3]
  rw [← h3,← h6]
  exact InternalRoute.route hr

theorem CloudWindow.adjacentCancel {h : R3 → ℝ} {T e A B : ℝ} {f : GasField}
    (hw : CloudWindow h T e A B f) (hx : Measurable X)
    (hp : P.onTrack hd X) (hq : Q.onTrack hd X) :
    (Q.trim d ((adjacentPair hx hp hq).target hd)).flux f d X =
    (P.trim d ((adjacentPair hx hp hq).source hd)).flux f d X :=
  hw.partialCancel hd hx (adjacentPair hx hp hq) (fun _ _ => adjacentRelated hp hq)
end P23081
