import PartnerChart
open MeasureTheory Real Set
namespace P23081

theorem extendImpact {X Y : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [PolishSpace X] [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [PolishSpace Y]
    {E : Set X} {F : X → Y} (hm : MeasurableSet E) (hf : Measurable F) (hi : InjOn F E)
    {u : X → ENNReal} (hu : Measurable u) :
    ∃ g : Y → ENNReal, Measurable g ∧ ∀ x ∈ E, g (F x) = u x := by
  letI := hm.standardBorel
  have he := (hf.comp (measurable_subtype_coe (p := fun x => x ∈ E))).measurableEmbedding
    (fun x y h => Subtype.ext (hi x.property y.property h))
  exact ⟨_,he.measurable_extend (hu.comp measurable_subtype_coe) (measurable_const (a := 0)),
    fun x hx => he.injective.extend_apply _ _ ⟨x,hx⟩⟩

abbrev ImpactData (k : ℕ) := GasTuple k × R3 × ℝ × R3
variable {k : ℕ} {b : Bool} {d : ℝ} {D : Set (ImpactData k)}

structure ImpactPatch (v : R3) (b : Bool) (D : Set (ImpactData k)) : Prop where
  meas : MeasurableSet D
  side : ∀ y, tubeOneSide {q | (y,q) ∈ D} v b
  regular : ∀ y w r n, (y,w,r,n) ∈ D → 0 < r ∧ ‖n‖ = 1

noncomputable def impactMap (a v : R3) (d : ℝ) (j : Fin (k+1)) (p : ImpactData k) :=
  insertPartner j (freePartner a v d p.2.2.1 p.2.1 p.2.2.2) p.1

theorem impactMapMeas (a v : R3) (d : ℝ) (j : Fin (k+1)) :
    Measurable (impactMap a v d j) := by
  unfold impactMap freePartner
  simp only [← splitPartnerInv]
  fun_prop

theorem ImpactPatch.injective (a v : R3) (hd : 0 < d) (j : Fin (k+1))
    (h : ImpactPatch v b D) : InjOn (impactMap a v d j) D := by
  rintro ⟨y,w,r,n⟩ hp ⟨z,u,s,m⟩ hq he
  have hh := congrArg (splitPartner j) he
  simp only [impactMap,← splitPartnerInv,MeasurableEquiv.apply_symm_apply,
    freePartner,Prod.mk.injEq] at hh
  obtain ⟨⟨heq,rfl⟩,rfl⟩ := hh
  obtain ⟨hr,hn⟩ := h.regular _ _ _ _ hp
  obtain ⟨hs,hm⟩ := h.regular _ _ _ _ hq
  obtain ⟨rfl,rfl⟩ := tubeEventUnique a v hd (h.side y) hr hs hn hm hp hq heq
  rfl
end P23081
