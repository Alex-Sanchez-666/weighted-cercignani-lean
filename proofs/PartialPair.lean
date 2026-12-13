import PatchTrim
open MeasureTheory Real Set
namespace P23081
variable {N : ℕ} {d : ℝ} {R : GasTuple N → GasTuple N → Prop}

structure PartialPair (d : ℝ) (R : GasTuple N → GasTuple N → Prop) : Prop where
  meas : Measurable (Function.uncurry R)
  path : ∀ x y, R x y → hiddenLink d x y
  first : ∀ x y z, R x y → R x z → y = z
  last : ∀ x y z, R y x → R z x → y = z

theorem PartialPair.source (h : PartialPair d R) (hd : 0 < d) :
    MeasurableSet {x | ∃ y, R x y} := by
  have he : {x | ∃ y, R x y} = {x | ∃ l : FlightCode N, R x ((forwardList hd l).act x)} := by
    ext x
    constructor
    · rintro ⟨y,hr⟩
      obtain ⟨l,_,he⟩ := (h.path _ _ hr).forward hd
      exact ⟨l,by rwa [he]⟩
    rintro ⟨l,hl⟩
    exact ⟨_,hl⟩
  rw [he]
  exact measurableSet_setOf.mpr (Measurable.exists fun l =>
    h.meas.comp (measurable_id.prodMk (forwardList hd l).meas))

theorem PartialPair.target (h : PartialPair d R) (hd : 0 < d) :
    MeasurableSet {y | ∃ x, R x y} := by
  have he : {y | ∃ x, R x y} = {y | ∃ l : FlightCode N, R ((undoList hd l).act y) y} := by
    ext y
    constructor
    · rintro ⟨x,hr⟩
      obtain ⟨l,_,he⟩ := (h.path _ _ hr).chart hd
      exact ⟨l,by rwa [he]⟩
    rintro ⟨l,hl⟩
    exact ⟨_,hl⟩
  rw [he]
  exact measurableSet_setOf.mpr (Measurable.exists fun l =>
    h.meas.comp ((undoList hd l).meas.prodMk measurable_id))

theorem PartialPair.pairing (h : PartialPair d R) :
    HiddenPairing d {x | ∃ y, R x y} {y | ∃ x, R x y} R := by
  refine ⟨h.meas,h.path,fun x y hr => ⟨⟨y,hr⟩,⟨x,hr⟩⟩,?_,?_⟩
  · rintro x ⟨y,hr⟩
    exact ⟨y,hr,fun z hz => h.first _ _ _ hz hr⟩
  rintro y ⟨x,hr⟩
  exact ⟨x,hr,fun z hz => h.last _ _ _ hz hr⟩
end P23081
