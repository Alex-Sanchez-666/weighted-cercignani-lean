import TubeCut
open MeasureTheory Real Set Filter
open scoped Classical
namespace P23081
noncomputable section

def tubeState (a v : R3) (d : ℝ) (p : GasState) : GasState :=
  (tubePoint a (v-p.2) d p.1,p.2)

def stateCut (D : Set (R3 × ℝ × R3)) : Set GasState :=
  {p | p.1 ≠ 0 ∧ (p.2,‖p.1‖,tubeNormal p.1) ∈ D}

def tubeOneSide (D : Set (R3 × ℝ × R3)) (v : R3) (b : Bool) : Prop :=
  ∀ w r n, (w,r,n) ∈ D → 0 < r → ‖n‖ = 1 →
    if b then 0 < inner ℝ (v-w) n else inner ℝ (v-w) n < 0

theorem stateCutMeas {D : Set (R3 × ℝ × R3)} (hm : MeasurableSet D) :
    MeasurableSet (stateCut D) :=
  ((measurableSet_singleton (0:R3)).compl.preimage measurable_fst).inter
    (hm.preimage (measurable_snd.prodMk (measurable_fst.norm.prodMk (tubeNormalMeas.comp measurable_fst))))

theorem tubeStateInj (a v : R3) {d : ℝ} (hd : 0 < d) {b : Bool}
    {D : Set (R3 × ℝ × R3)} (hs : tubeOneSide D v b) :
    InjOn (tubeState a v d) (stateCut D) := by
  rintro ⟨x,w⟩ hx ⟨y,u⟩ hy he
  obtain rfl : w = u := congrArg Prod.snd he
  have hi := (tubeInjective a (v-w) hd b).mono
    (tubeCutSide (D := {p | (w,p) ∈ D}) (hs w))
  exact Prod.ext (hi hx hy (congrArg Prod.fst he)) rfl

theorem tubeStateImage (a v : R3) {d : ℝ} (hd : 0 < d) {b : Bool}
    {D : Set (R3 × ℝ × R3)} (hm : MeasurableSet D) (hs : tubeOneSide D v b) :
    MeasurableSet (tubeState a v d '' stateCut D) := by
  have hf : Measurable (tubeState a v d) := by unfold tubeState tubePoint tubeNormal; fun_prop
  exact (stateCutMeas hm).image_of_measurable_injOn hf (tubeStateInj a v hd hs)

theorem tubeStateSlice (a v w : R3) (d : ℝ) (D : Set (R3 × ℝ × R3)) :
    (fun x => (x,w)) ⁻¹' (tubeState a v d '' stateCut D) =
      tubePoint a (v-w) d '' tubeCut {p | (w,p) ∈ D} := by
  ext x
  constructor
  · rintro ⟨⟨z,u⟩,hz,he⟩
    obtain rfl : u = w := congrArg Prod.snd he
    exact ⟨z,hz,congrArg Prod.fst he⟩
  rintro ⟨z,hz,rfl⟩
  exact ⟨(z,w),hz,rfl⟩
end
end P23081
