import BalancedPatches
open MeasureTheory Set
namespace P23081
variable {N : ℕ} {d : ℝ} {A B : Set (GasTuple N)}

theorem chooseChart {ι : Type} [Countable ι] [Nonempty ι]
    (C : ι → VolumeChart (volume : Measure (GasTuple N)))
    {R : GasTuple N → GasTuple N → Prop} (hm : Measurable (Function.uncurry R))
    (hc : ∀ x ∈ A, ∃ i, R x ((C i).act x)) :
    ∃ F, Measurable F ∧ ∀ x ∈ A, R x (F x) := by
  obtain ⟨F,hf,hh,_⟩ := selectMeas (fun x i => R x ((C i).act x))
    (fun x i => (C i).act x) id
    (fun i => hm.comp (measurable_id.prodMk (C i).meas)) (fun i => (C i).meas) measurable_id
  refine ⟨F,hf,fun x hx => ?_⟩
  obtain ⟨i,hi,he⟩ := hh x (hc x hx)
  rwa [he]

structure HiddenPairing (d : ℝ) (A B : Set (GasTuple N))
    (R : GasTuple N → GasTuple N → Prop) : Prop where
  meas : Measurable (Function.uncurry R)
  path : ∀ x y, R x y → hiddenLink d x y
  bounds : ∀ x y, R x y → x ∈ A ∧ y ∈ B
  first : ∀ x ∈ A, ∃! y, R x y
  last : ∀ y ∈ B, ∃! x, R x y

theorem HiddenPairing.maps {R : GasTuple N → GasTuple N → Prop}
    (h : HiddenPairing d A B R) (hd : 0 < d) (ha : MeasurableSet A) (hb : MeasurableSet B) :
    ∃ F G, HiddenMatch d A B F G ∧ ∀ x ∈ A, R x (F x) := by
  obtain ⟨F,hf,hF⟩ := chooseChart (forwardList hd) h.meas (A := A) (by
    intro x hx
    obtain ⟨y,hy,_⟩ := h.first x hx
    obtain ⟨l,_,he⟩ := (h.path _ _ hy).forward hd
    exact ⟨l,by rwa [he]⟩)
  obtain ⟨G,hg,hG⟩ := chooseChart (undoList hd) (R := fun y x => R x y)
    (h.meas.comp measurable_swap) (A := B) (by
      intro y hy
      obtain ⟨x,hx,_⟩ := h.last y hy
      obtain ⟨l,_,he⟩ := (h.path _ _ hx).chart hd
      exact ⟨l,by rwa [he]⟩)
  refine ⟨F,G,⟨ha,hb,hf,hg,?_,?_,fun x hx => h.path _ _ (hF x hx)⟩,hF⟩
  · intro x hx
    have hy := (h.bounds _ _ (hF x hx)).2
    exact ⟨hy,(h.last _ hy).unique (hG _ hy) (hF x hx)⟩
  intro y hy
  have hx := (h.bounds _ _ (hG y hy)).1
  exact ⟨hx,(h.first _ hx).unique (hF _ hx) (hG y hy)⟩
end P23081
