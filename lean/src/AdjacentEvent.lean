import PatchTrack
open MeasureTheory Real Set
namespace P23081
variable {α : Type} [MeasurableSpace α] {s k N : ℕ} {d : ℝ} {X : ℝ → GasTuple s}

theorem joinedMeas (hx : Measurable X) {r : α → ℝ} {p : α → GasTuple k}
    (hr : Measurable r) (hp : Measurable p) :
    Measurable (fun a => joinedLine X (r a) (p a)) := by
  have ha : Measurable (fun a => atImpact (r a) (p a)) := by
    unfold atImpact travel back
    fun_prop
  exact (tupleSplit (tupleOrder s k)).symm.measurable.comp ((hx.comp hr).prodMk ha)

theorem betweenMeas (hd : 0 < d) (hx : Measurable X)
    {r t : α → ℝ} {p q : α → GasTuple k} (hr : Measurable r) (hp : Measurable p)
    (ht : Measurable t) (hq : Measurable q) :
    Measurable (fun a => betweenContacts d X (r a) (p a) (t a) (q a)) := by
  have ha := (unpackMeas _).comp (joinedMeas hx hr hp)
  have hb := (unpackMeas _).comp (joinedMeas hx ht hq)
  exact internalMeas _ hd hr ht ha.fst ha.snd hb.fst hb.snd

theorem singleMeas (d : ℝ) {p : α → GasTuple N} (hp : Measurable p) (i j : Fin N) :
    Measurable (fun a => singleContact d (p a) i j) := by
  unfold singleContact
  apply Measurable.forall
  intro u
  apply Measurable.forall
  intro v
  apply Measurable.imp measurable_const
  apply Measurable.imp measurable_const
  apply Measurable.imp measurable_const
  exact measurableSet_setOf.mp (measurableSet_lt measurable_const
    ((((measurable_pi_apply u).comp hp).fst.sub ((measurable_pi_apply v).comp hp).fst).norm))

def adjacentEvent (hd : 0 < d) (X : ℝ → GasTuple s) (P : ContactPatch s k true)
    (Q : ContactPatch s k false) (p q : GasTuple (k+1)) : Prop :=
  p ∈ P.region d ∧ q ∈ Q.region d ∧
  singleContact d (joinedLine X (P.clock hd p) p) (obsIndex (k+1) P.i) (hidIndex s P.j) ∧
  betweenContacts d X (P.clock hd p) p (Q.clock hd q) q

theorem adjacentMeas (hd : 0 < d) (hx : Measurable X) (P : ContactPatch s k true)
    (Q : ContactPatch s k false) :
    Measurable (Function.uncurry (adjacentEvent hd X P Q)) := by
  have hr : Measurable (fun z : GasTuple (k+1) × GasTuple (k+1) => P.clock hd z.1) := (P.clockMeas hd).comp measurable_fst
  have ht : Measurable (fun z : GasTuple (k+1) × GasTuple (k+1) => Q.clock hd z.2) := (Q.clockMeas hd).comp measurable_snd
  exact (measurableSet_setOf.mp ((P.regionMeas hd).preimage measurable_fst)).and
    ((measurableSet_setOf.mp ((Q.regionMeas hd).preimage measurable_snd)).and
      ((singleMeas d (joinedMeas hx hr measurable_fst) _ _).and
        (betweenMeas hd hx hr measurable_fst ht measurable_snd)))
end P23081
