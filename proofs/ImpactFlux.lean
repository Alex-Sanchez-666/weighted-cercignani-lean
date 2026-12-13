import ImpactTrace
open MeasureTheory Real Set
open scoped Classical
namespace P23081
variable {k s : ℕ} {h : R3 → ℝ} {T e A B d : ℝ} {f : GasField}
    {b : Bool} {D : Set (ImpactData k)}

theorem impactPolish (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] [PolishSpace X] [PolishSpace Y] :
    PolishSpace (X × Y) := by infer_instance

theorem CloudWindow.impactFlux (hw : CloudWindow h T e A B f) (hd : 0 < d)
    {x : ℝ → GasTuple s} (hx : Measurable x) (i : Fin s) (j : Fin (k+1))
    (a v : R3) (hp : ImpactPatch v b D) :
    ∃ g : GasTuple (k+1) → ENNReal, Measurable g ∧
      (∀ p ∈ D, g (impactMap a v d j p) = impactTrace f d x i p) ∧
      (∫⁻ z in partnerEvent a v d j D, g z) =
        ∫⁻ r in Ioi (0:ℝ), ∫⁻ w : R3, ∫⁻ n, ENNReal.ofReal (d^2 * |inner ℝ (v-w) n|) *
          (∫⁻ y : GasTuple k, if (toIntercept r y,w,r,n) ∈ D then
            partnerTrace f d r (x r) i w n j y else 0) ∂surface := by
  letI : PolishSpace (GasTuple k) := inferInstance
  letI : PolishSpace (R3 × ℝ × R3) := inferInstance
  letI : PolishSpace (ImpactData k) := impactPolish (GasTuple k) (R3 × ℝ × R3)
  obtain ⟨g,hg,he⟩ := extendImpact hp.meas (impactMapMeas a v d j)
    (hp.injective a v hd j) (hw.impactTraceMeas hd hx i)
  refine ⟨g,hg,he,?_⟩
  rw [partnerChart a v hd j hp.meas hp.side hg]
  apply lintegral_congr
  intro r
  apply lintegral_congr
  intro w
  apply lintegral_congr
  intro n
  apply congrArg (_ * ·)
  apply lintegral_congr
  intro y
  by_cases hu : (toIntercept r y,w,r,n) ∈ D
  · simp only [if_pos hu]
    exact (he _ hu).trans (impactTraceEq hd f x i j y w r n)
  simp only [if_neg hu]
end P23081
