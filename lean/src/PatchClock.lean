import JoinedLines
open MeasureTheory Real Set
namespace P23081

theorem extendTime {X Y : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [PolishSpace X] [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [PolishSpace Y]
    {E : Set X} {F : X → Y} (hm : MeasurableSet E) (hf : Measurable F) (hi : InjOn F E)
    {u : X → ℝ} (hu : Measurable u) :
    ∃ g : Y → ℝ, Measurable g ∧ ∀ x ∈ E, g (F x) = u x := by
  letI := hm.standardBorel
  have he := (hf.comp (measurable_subtype_coe (p := fun x => x ∈ E))).measurableEmbedding
    (fun x y h => Subtype.ext (hi x.property y.property h))
  exact ⟨_,he.measurable_extend (hu.comp measurable_subtype_coe) (measurable_const (a := 0)),
    fun x hx => he.injective.extend_apply _ _ ⟨x,hx⟩⟩

variable {s k : ℕ} {d : ℝ} {b : Bool}

theorem ContactPatch.hasClock (P : ContactPatch s k b) (hd : 0 < d) :
    ∃ g : GasTuple (k+1) → ℝ, Measurable g ∧
      ∀ p ∈ P.D, g (impactMap P.a P.v d P.j p) = p.2.2.1 := by
  letI : PolishSpace (ImpactData k) := impactPolish (GasTuple k) (R3 × ℝ × R3)
  exact extendTime P.valid.meas (impactMapMeas _ _ _ _) (P.valid.injective _ _ hd _)
    measurable_snd.snd.fst

noncomputable def ContactPatch.clock (P : ContactPatch s k b) (hd : 0 < d) :=
  (P.hasClock hd).choose

theorem ContactPatch.clockMeas (P : ContactPatch s k b) (hd : 0 < d) :
    Measurable (P.clock hd) := (P.hasClock hd).choose_spec.1

theorem interceptCancel (r : ℝ) (y : GasTuple k) : toIntercept r (atImpact r y) = y := by
  funext i
  simp [toIntercept,atImpact,travel,back]

theorem ContactPatch.readClock (P : ContactPatch s k b) (hd : 0 < d)
    {p : GasTuple (k+1)} (hp : p ∈ P.region d) :
    ∃ w n y, (toIntercept (P.clock hd p) y,w,P.clock hd p,n) ∈ P.D ∧
      p = impactMap P.a P.v d P.j (toIntercept (P.clock hd p) y,w,P.clock hd p,n) := by
  rw [P.regionImage] at hp
  obtain ⟨⟨u,w,r,n⟩,hu,rfl⟩ := hp
  have hh : P.clock hd (impactMap P.a P.v d P.j (u,w,r,n)) = r :=
    (P.hasClock hd).choose_spec.2 _ hu
  rw [hh]
  exact ⟨w,n,atImpact r u,by rwa [interceptCancel],by rw [interceptCancel]⟩

theorem ContactPatch.regionMeas (P : ContactPatch s k b) (hd : 0 < d) :
    MeasurableSet (P.region d) := partnerEventMeas _ _ hd _ P.valid.meas P.valid.side
end P23081
