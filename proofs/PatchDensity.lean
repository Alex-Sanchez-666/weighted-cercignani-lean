import PassageUnique
open MeasureTheory Real Set
namespace P23081
variable {s k : ℕ} {ι κ : Type} {b : Bool} {d t : ℝ} {hd : 0 < d} {X : ℝ → GasTuple s}

variable {h : R3 → ℝ} {T e A B : ℝ} {f : GasField}

def PatchDensity (U : ContactPatch s k b) (f : GasField) (d : ℝ) (X : ℝ → GasTuple s)
    (g : GasTuple (k+1) → ENNReal) :=
  Measurable g ∧ (∀ z ∈ U.D, g (impactMap U.a U.v d U.j z) = impactTrace f d X U.i z) ∧
  (∫⁻ p in U.region d, g p) = U.flux f d X

theorem CloudWindow.patchDensity (hw : CloudWindow h T e A B f) (hd : 0 < d) (hx : Measurable X)
    (U : ContactPatch s k b) : ∃ g, PatchDensity U f d X g :=
  hw.impactFlux hd hx U.i U.j U.a U.v U.valid

noncomputable def PatchFamily.density (U : PatchFamily ι k hd X t b)
    (hw : CloudWindow h T e A B f) (hx : Measurable X) : Option ι → GasTuple (k+1) → ENNReal
  | none => endpointWeight f d X (if b then 0 else t)
  | some i => (hw.patchDensity hd hx (U.patch i)).choose

theorem PatchFamily.densityMeas (U : PatchFamily ι k hd X t b)
    (hw : CloudWindow h T e A B f) (hx : Measurable X) (i : Option ι) :
    Measurable (U.density hw hx i) := by
  cases i with
  | none => exact hw.endpointMeas hd X _ _
  | some i => exact (hw.patchDensity hd hx (U.patch i)).choose_spec.1

theorem PatchFamily.restrictDensity (U : PatchFamily ι k hd X t b)
    (hw : CloudWindow h T e A B f) (hx : Measurable X) (i : ι)
    {E : Set (GasTuple (k+1))} (hm : MeasurableSet E) (he : E ⊆ (U.patch i).region d) :
    (∫⁻ p in E, U.density hw hx (some i) p) = ((U.patch i).trim d hm).flux f d X := by
  obtain ⟨g,_,hg,ig⟩ := hw.trimIntegral hd hx (U.patch i) hm he
  refine Eq.trans (setLIntegral_congr_fun hm ?_) ig
  intro p hp
  have h1 := he hp
  rw [ContactPatch.regionImage] at h1
  obtain ⟨z,hz,rfl⟩ := h1
  exact ((hw.patchDensity hd hx (U.patch i)).choose_spec.2.1 z hz).trans
    (hg _ hp z hz rfl).symm
end P23081
