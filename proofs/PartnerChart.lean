import PartnerOrderIntegral
open MeasureTheory Real Set
open scoped Classical
namespace P23081
variable {k : ℕ} {b : Bool} {d : ℝ} {D : Set (GasTuple k × R3 × ℝ × R3)}

noncomputable def freePartner (a v : R3) (d r : ℝ) (w n : R3) :=
  (a + r • (v-w) - d • n,w)

theorem partnerChart (a v : R3) (hd : 0 < d) (j : Fin (k+1)) (hm : MeasurableSet D)
    (hs : ∀ y, tubeOneSide {q | (y,q) ∈ D} v b)
    {g : GasTuple (k+1) → ENNReal} (hg : Measurable g) :
    (∫⁻ z in partnerEvent a v d j D, g z) =
      ∫⁻ r in Ioi (0:ℝ), ∫⁻ w : R3, ∫⁻ n, ENNReal.ofReal (d^2 * |inner ℝ (v-w) n|) *
        (∫⁻ y : GasTuple k, if (toIntercept r y,w,r,n) ∈ D then
          g (insertPartner j (freePartner a v d r w n) (toIntercept r y)) else 0) ∂surface := by
  let F := fun p : GasTuple k × R3 × ℝ × R3 =>
    if p ∈ D then ENNReal.ofReal (d^2 * |inner ℝ (v-p.2.1) p.2.2.2|) *
      g (insertPartner j (freePartner a v d p.2.2.1 p.2.1 p.2.2.2) p.1) else 0
  have hf : Measurable F := by
    apply Measurable.ite hm _ measurable_const
    apply Measurable.mul (by fun_prop)
    apply hg.comp
    simp only [← splitPartnerInv,freePartner]
    fun_prop
  rw [partnerEventIntegral a v hd j hm hs hg]
  refine (partnerOrderIntegral hf).trans ?_
  apply lintegral_congr
  intro r
  apply lintegral_congr
  intro w
  apply lintegral_congr
  intro n
  dsimp only [F]
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro y
  simp [mul_ite]
end P23081
