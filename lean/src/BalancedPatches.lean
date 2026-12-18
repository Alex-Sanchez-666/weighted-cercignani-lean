import HiddenMatch
open MeasureTheory Real Set
open scoped Classical
namespace P23081
variable {s k : ℕ} {h : R3 → ℝ} {T e A B d : ℝ} {f : GasField}

structure ContactPatch (s k : ℕ) (b : Bool) where
  i : Fin s
  j : Fin (k+1)
  a : R3
  v : R3
  D : Set (ImpactData k)
  valid : ImpactPatch v b D

variable {b : Bool}

def ContactPatch.region (P : ContactPatch s k b) (d : ℝ) :=
  partnerEvent P.a P.v d P.j P.D

noncomputable def ContactPatch.flux (P : ContactPatch s k b) (f : GasField)
    (d : ℝ) (X : ℝ → GasTuple s) :=
  ∫⁻ r in Ioi (0:ℝ), ∫⁻ w : R3, ∫⁻ n, ENNReal.ofReal (d^2 * |inner ℝ (P.v-w) n|) *
    (∫⁻ y : GasTuple k, if (toIntercept r y,w,r,n) ∈ P.D then
      partnerTrace f d r (X r) P.i w n P.j y else 0) ∂surface

def ContactPatch.related (P : ContactPatch s k true) (Q : ContactPatch s k false)
    (d : ℝ) (X : ℝ → GasTuple s) (p q : GasTuple (k+1)) : Prop :=
  ∃ r w n y t w' n' y',
    (toIntercept r y,w,r,n) ∈ P.D ∧ (toIntercept t y',w',t,n') ∈ Q.D ∧
    p = impactMap P.a P.v d P.j (toIntercept r y,w,r,n) ∧
    q = impactMap Q.a Q.v d Q.j (toIntercept t y',w',t,n') ∧
    (X r P.i).2 = P.v ∧ (X t Q.i).2 = Q.v ∧
    singleContact d (mixedState d (X r) P.i w n P.j y) (obsIndex (k+1) P.i) (hidIndex s P.j) ∧
    phaseRoute d r (mixedState d (X r) P.i w n P.j y) t (mixedState d (X t) Q.i w' n' Q.j y')

theorem CloudWindow.cancelPatches (hw : CloudWindow h T e A B f) (hd : 0 < d)
    {X : ℝ → GasTuple s} (hx : Measurable X)
    (P : ContactPatch s k true) (Q : ContactPatch s k false)
    {F G : GasTuple (k+1) → GasTuple (k+1)}
    (hm : HiddenMatch d (P.region d) (Q.region d) F G)
    (hr : ∀ p ∈ P.region d, P.related Q d X p (F p)) :
    Q.flux f d X = P.flux f d X := by
  obtain ⟨g,hg,eg,ig⟩ := hw.impactFlux hd hx P.i P.j P.a P.v P.valid
  obtain ⟨u,hu,eu,iu⟩ := hw.impactFlux hd hx Q.i Q.j Q.a Q.v Q.valid
  refine iu.symm.trans ((hm.balance hd hu (f := g) ?_).trans ig)
  intro p hp
  obtain ⟨r,w,n,y,t,w',n',y',h1,h2,h3,h4,h5,h6,h7,h8⟩ := hr p hp
  obtain ⟨hR,hn⟩ := P.valid.regular _ _ _ _ h1
  obtain ⟨hT,hn'⟩ := Q.valid.regular _ _ _ _ h2
  rw [h4,eu _ h2,h3,eg _ h1]
  refine impactTraceCancel hd hR hn ?_ h7 ?_ h8 f
  · rw [h5]
    exact P.valid.side _ _ _ _ h1 hR hn
  rw [h6]
  exact Q.valid.side _ _ _ _ h2 hT hn'
end P23081
