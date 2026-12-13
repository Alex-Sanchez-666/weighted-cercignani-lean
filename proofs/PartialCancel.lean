import PartialPair
open MeasureTheory Real Set
namespace P23081
variable {s k : ℕ} {h : R3 → ℝ} {T e A B d : ℝ} {f : GasField}
    {X : ℝ → GasTuple s} {P : ContactPatch s k true} {Q : ContactPatch s k false}
    {p q : GasTuple (k+1)}

theorem ContactPatch.related.regions (hr : P.related Q d X p q) :
    p ∈ P.region d ∧ q ∈ Q.region d := by
  obtain ⟨r,w,n,y,t,w',n',y',h1,h2,h3,h4,_⟩ := hr
  rw [regionImage,regionImage]
  exact ⟨⟨_,h1,h3.symm⟩,⟨_,h2,h4.symm⟩⟩

theorem ContactPatch.related.trim (hr : P.related Q d X p q)
    {C E : Set (GasTuple (k+1))} (hc : MeasurableSet C) (he : MeasurableSet E)
    (hp : p ∈ C) (hq : q ∈ E) :
    (P.trim d hc).related (Q.trim d he) d X p q := by
  obtain ⟨r,w,n,y,t,w',n',y',h1,h2,h3,h4,hh⟩ := hr
  subst p q
  exact ⟨r,w,n,y,t,w',n',y',⟨h1,hp⟩,⟨h2,hq⟩,rfl,rfl,hh⟩

theorem CloudWindow.partialCancel (hw : CloudWindow h T e A B f) (hd : 0 < d)
    (hx : Measurable X) {R : GasTuple (k+1) → GasTuple (k+1) → Prop}
    (hm : PartialPair d R) (hr : ∀ p q, R p q → P.related Q d X p q) :
    (Q.trim d (hm.target hd)).flux f d X = (P.trim d (hm.source hd)).flux f d X := by
  obtain ⟨F,G,hfg,hh⟩ := hm.pairing.maps hd (hm.source hd) (hm.target hd)
  have ha : (P.trim d (hm.source hd)).region d = {x | ∃ y, R x y} := by
    rw [ContactPatch.regionTrim]
    exact inter_eq_self_of_subset_right (by rintro x ⟨y,hy⟩; exact (hr _ _ hy).regions.1)
  have hb : (Q.trim d (hm.target hd)).region d = {y | ∃ x, R x y} := by
    rw [ContactPatch.regionTrim]
    exact inter_eq_self_of_subset_right (by rintro y ⟨x,hx⟩; exact (hr _ _ hx).regions.2)
  refine hw.cancelPatches hd hx _ _ (F := F) (G := G) (by rwa [ha,hb]) ?_
  intro p hp
  rw [ha] at hp
  exact (hr _ _ (hh p hp)).trim _ _ hp ⟨p,hh p hp⟩
end P23081
