import FlightPatch
open MeasureTheory Real Set
open scoped Classical
namespace P23081
variable {s k : ℕ} {h : R3 → ℝ} {T e A B d : ℝ} {f : GasField}

noncomputable def flightRate (f : GasField) (d : ℝ) (k : ℕ) (b : Bool)
    (r : ℝ) (x : GasTuple s) (i : Fin s) (w n : R3) :=
  if hitSign b (inner ℝ ((x i).2-w) n) then
    ENNReal.ofReal (d^2 * |inner ℝ ((x i).2-w) n|) *
      sliceMass (incomingWeight f d r) k (attachParticle d x i w n) else 0

theorem CloudWindow.flightCurrent (hw : CloudWindow h T e A B f) (hd : 0 < d)
    {x : ℝ → GasTuple s} (hx : Measurable x) (i : Fin s) (j : Fin (k+1))
    (a v : R3) (b : Bool) {I : Set ℝ} (hm : MeasurableSet I) (hi : I ⊆ Ioi 0)
    (hv : ∀ r ∈ I, (x r i).2 = v) :
    ∃ g : GasTuple (k+1) → ENNReal, Measurable g ∧
      (∀ p ∈ flightPatch k I v b, g (impactMap a v d j p) = impactTrace f d x i p) ∧
      (∫⁻ z in partnerEvent a v d j (flightPatch k I v b), g z) =
        ∫⁻ r in I, ∫⁻ w : R3, ∫⁻ n, flightRate f d k b r (x r) i w n ∂surface := by
  obtain ⟨g,hg,he,hu⟩ := hw.impactFlux hd hx i j a v (flightRegular hm hi v b)
  refine ⟨g,hg,he,hu.trans ?_⟩
  have hR : (volume.restrict (Ioi (0:ℝ))).restrict I = volume.restrict I := by
    rw [Measure.restrict_restrict hm,inter_eq_self_of_subset_left hi]
  rw [← hR]
  rw [← lintegral_indicator hm]
  apply lintegral_congr
  intro r
  by_cases hr : r ∈ I
  · rw [indicator_of_mem hr]
    apply lintegral_congr
    intro w
    apply lintegral_congr_ae
    filter_upwards [surfaceUnit] with n hn
    rw [flightSlice hd f (x r) i j I r w v n hn b]
    simp [flightRate,hv r hr,hr,mul_ite]
  rw [indicator_of_notMem hr]
  simp [flightPatch,hr]
end P23081
