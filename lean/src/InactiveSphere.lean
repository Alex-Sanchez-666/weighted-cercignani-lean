import InactiveAngle
open MeasureTheory Real Set Filter Topology
namespace P23081
variable {h : R3 → ℝ} {T e A B d t r c C : ℝ} {f : GasField}

variable {b : ℝ → ℝ}

noncomputable def fullAngular (b : ℝ → ℝ) (H : SpherePhase → ℝ) (z : SpherePhase) :=
  let u := z.1.1-z.1.2
  b (deflection u z.2) * H (z.1,‖u‖ • z.2)

theorem FiniteAngular.zeroIntegral (hb : FiniteAngular b) (hz : ¬0 < angularMoment b)
    {H : SpherePhase → ℝ} (hd : ∀ x, H ((x,x),0) = 0) :
    (∫ z, fullAngular b H z ∂sphereBase) = 0 := by
  have hm : Measurable (fun z : SpherePhase => b (deflection (z.1.1-z.1.2) z.2)) := by
    unfold deflection
    exact hb.meas.comp (measurable_arccos.comp (by fun_prop))
  have hs : MeasurableSet {z : SpherePhase | z.1.1 = z.1.2 ∨ b (deflection (z.1.1-z.1.2) z.2) = 0} :=
    (measurableSet_eq_fun measurable_fst.fst measurable_fst.snd).union (measurableSet_eq_fun hm measurable_const)
  have ha : ∀ᵐ z ∂sphereBase, z.1.1 = z.1.2 ∨ b (deflection (z.1.1-z.1.2) z.2) = 0 := by
    apply (Measure.ae_prod_iff_ae_ae hs).mpr
    filter_upwards with p
    by_cases h : p.1 = p.2
    · exact Eventually.of_forall fun y => .inl h
    filter_upwards [hb.zeroSurface hz (sub_ne_zero.mpr h)] with y hy
    exact .inr hy
  apply integral_eq_zero_of_ae
  filter_upwards [ha] with z hz'
  rcases z with ⟨⟨x,y⟩,n⟩
  change x = y ∨ b (deflection (x-y) n) = 0 at hz'
  rcases hz' with rfl|hn
  · simp [fullAngular,hd]
  simp [fullAngular,hn]

noncomputable def allD (γ : ℝ) (b : ℝ → ℝ) (g : R3 → ℝ) :=
  ∫ z, fullAngular b (fun p => ‖p.1.1-p.1.2‖^γ *
    diss (g p.1.1*g p.1.2) (g (afterPlus p)*g (afterMinus p))) z ∂sphereBase

noncomputable def allQ (γ : ℝ) (b : ℝ → ℝ) (g : R3 → ℝ) :=
  ∫ z, fullAngular b (fun p => M p.1.1*M p.1.2*‖p.1.1-p.1.2‖^γ *
    ((g (afterPlus p)+g (afterMinus p)-g p.1.1-g p.1.2)^2/4)) z ∂sphereBase

theorem FiniteAngular.inactive (hb : FiniteAngular b) (hz : ¬0 < angularMoment b)
    (γ : ℝ) (g : R3 → ℝ) : allD γ b g = 0 ∧ allQ γ b g = 0 := by
  constructor
  · unfold allD
    apply hb.zeroIntegral hz
    intro x
    simp [diss,(postDiagonal x).1,(postDiagonal x).2]
  unfold allQ
  apply hb.zeroIntegral hz
  intro x
  simp [(postDiagonal x).1,(postDiagonal x).2]
end P23081
