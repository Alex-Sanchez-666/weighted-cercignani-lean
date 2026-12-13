import UntrimSlice
open MeasureTheory Real Set Filter
open scoped Classical
namespace P23081
variable {s k : ℕ} {d t r : ℝ} {x : GasTuple s} {X : ℝ → GasTuple s} {L : Set (GasTuple s)}
    {w n : R3} {i : Fin s} {j : Fin (k+1)} {b : Bool}

noncomputable def flightRow (f : GasField) (d : ℝ) (k : ℕ) (b : Bool)
    (X : ℝ → GasTuple s) (i : Fin s) (r : ℝ) :=
  ∫⁻ w : R3, ∫⁻ n, flightRate f d k b r (X r) i w n ∂surface

theorem lineFlux (hd : 0 < d) (hx : Measurable X) (l : FlightLabel L k) (f : GasField)
    (b : Bool) (hp : ∀ᵐ r ∂volume.restrict (Ioo 0 t), X r ∈ permitted d s) :
    (cleanLinePatch hd hx t b l).flux f d X =
      ∫⁻ r in lineTimes X t l.1.val, flightRow f d k b X l.2.1 r := by
  have hm := lineTimesMeas hx t l.1.val
  have hR : (volume.restrict (Ioi (0:ℝ))).restrict (lineTimes X t l.1.val) =
      volume.restrict (lineTimes X t l.1.val) := by
    rw [Measure.restrict_restrict hm,inter_eq_self_of_subset_left (fun _ h => h.1.1)]
  rw [← hR,← lintegral_indicator hm,ContactPatch.flux]
  rw [ae_restrict_iff' measurableSet_Ioo] at hp
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae hp] with r h
  by_cases hr : r ∈ lineTimes X t l.1.val
  · rw [indicator_of_mem hr,flightRow]
    apply lintegral_congr_ae
    filter_upwards [cleanNormalAE hd (h hr.1) l.2.1] with w hw
    apply lintegral_congr_ae
    filter_upwards [hw] with n hn
    change ENNReal.ofReal (d^2 * |inner ℝ ((l.1.val l.2.1).2-w) n|) *
      (∫⁻ y, if (toIntercept r y,w,r,n) ∈ (cleanLinePatch hd hx t b l).D then
        partnerTrace f d r (X r) l.2.1 w n l.2.2 y else 0) = _
    rw [cleanSlice hd hx l f (h hr.1) hn]
    simp only [linePatch]
    rw [flightSlice hd f (X r) l.2.1 l.2.2 _ r w _ n hn.1 b]
    have hv : (X r l.2.1).2 = (l.1.val l.2.1).2 := by rw [lineAtTime hr l.2.1]
    simp [flightRate,hv,hr,mul_ite]
  rw [indicator_of_notMem hr]
  simp [cleanLinePatch,ContactPatch.trim,linePatch,flightPatch,hr]
end P23081
