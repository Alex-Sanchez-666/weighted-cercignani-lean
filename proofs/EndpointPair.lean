import FirstMixed
open MeasureTheory Real Set
namespace P23081
variable {s k : ℕ} {d r t : ℝ} {X : ℝ → GasTuple s} {p q z : GasTuple k}

theorem betweenContacts.endUnique (h : betweenContacts d X r p t q)
    (g : betweenContacts d X r p t z) (hd : 0 < d) : q = z := by
  obtain ⟨ha,hb⟩ := (InternalRoute.route h).endpointEq (InternalRoute.route g) hd
  exact joinedRecover X t q z ha hb

theorem betweenContacts.startUnique (h : betweenContacts d X r p t q)
    (g : betweenContacts d X r z t q) (hd : 0 < d) : p = z := by
  obtain ⟨ha,hb⟩ := ((InternalRoute.route h).reverse 0).endpointEq
    ((InternalRoute.route g).reverse 0) hd
  exact joinedRecover X r p z ha (neg_inj.mp hb)

def uncutEvent (d : ℝ) (X : ℝ → GasTuple s) (t : ℝ) (p q : GasTuple k) :=
  betweenContacts d X 0 p t q

theorem uncutPair (hd : 0 < d) (hx : Measurable X) (t : ℝ) :
    PartialPair d (uncutEvent (k := k) d X t) :=
  ⟨betweenMeas hd hx measurable_const measurable_fst measurable_const measurable_snd,
    fun _ _ h => betweenContacts.hidden h,
    fun _ _ _ h g => betweenContacts.endUnique h g hd,
    fun _ _ _ h g => betweenContacts.startUnique h g hd⟩

def firstEvent (hd : 0 < d) (X : ℝ → GasTuple s) (Q : ContactPatch s k false)
    (p q : GasTuple (k+1)) :=
  q ∈ Q.region d ∧ betweenContacts d X 0 p (Q.clock hd q) q

def lastEvent (hd : 0 < d) (X : ℝ → GasTuple s) (t : ℝ) (P : ContactPatch s k true)
    (p q : GasTuple (k+1)) :=
  p ∈ P.region d ∧
  singleContact d (joinedLine X (P.clock hd p) p) (obsIndex (k+1) P.i) (hidIndex s P.j) ∧
  betweenContacts d X (P.clock hd p) p t q

variable {P : ContactPatch s k true} {Q : ContactPatch s k false} {hd : 0 < d}

theorem firstPair (hx : Measurable X) (hq : Q.onTrack hd X) :
    PartialPair d (firstEvent hd X Q) := by
  refine ⟨?_,fun _ _ h => h.2.hidden,?_,fun _ _ _ h g => h.2.startUnique g.2 hd⟩
  · have ht : Measurable (fun z : GasTuple (k+1) × GasTuple (k+1) => Q.clock hd z.2) :=
      (Q.clockMeas hd).comp measurable_snd
    exact (measurableSet_setOf.mp ((Q.regionMeas hd).preimage measurable_snd)).and
      (betweenMeas hd hx measurable_const measurable_fst ht measurable_snd)
  intro x y z h g
  obtain ⟨he,ha,hb⟩ := InternalRoute.nextUnique h.2 g.2 hd (hq.cross h.1) (hq.cross g.1)
  rw [he] at ha hb
  exact joinedRecover X _ _ _ ha hb

theorem lastPair (hx : Measurable X) (hp : P.onTrack hd X) (t : ℝ) :
    PartialPair d (lastEvent hd X t P) := by
  refine ⟨?_,fun _ _ h => h.2.2.hidden,fun _ _ _ h g => h.2.2.endUnique g.2.2 hd,?_⟩
  · have hr : Measurable (fun z : GasTuple (k+1) × GasTuple (k+1) => P.clock hd z.1) :=
      (P.clockMeas hd).comp measurable_fst
    exact (measurableSet_setOf.mp ((P.regionMeas hd).preimage measurable_fst)).and
      ((singleMeas d (joinedMeas hx hr measurable_fst) _ _).and
        (betweenMeas hd hx hr measurable_fst measurable_const measurable_snd))
  intro x y z h g
  obtain ⟨he,ha,hb⟩ := InternalRoute.prevUnique h.2.2 g.2.2 hd (hp.cross h.1) (hp.cross g.1)
  rw [he] at ha hb
  exact joinedRecover X _ _ _ ha hb
end P23081
