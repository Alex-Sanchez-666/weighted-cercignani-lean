import ProductProfiles
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

def unitCost (r θ : ℝ) := min 1 (r^2*θ^2)
def logCost (r θ : ℝ) := log (1+r^2*θ^2)
def momentCost (η r θ : ℝ) := min (r^η) (r^2*θ^2)
open Classical in
def tariff (b q : Kernel) (γ r θ : ℝ) :=
  if θ ∈ front then r^γ * (q r θ * b r θ) else 0
def rawQ (d : ℕ) (b q : Kernel) (γ r : ℝ) := r^γ * ∫ θ, q r θ ∂beta d (b r)

structure Charge (d : ℕ) (b q : Kernel) : Prop where
  meas : Measurable (uncurry q)
  pos : ∀ {r θ}, 0 < r → 0 ≤ q r θ
  upper : ∀ {r θ}, 0 < r → q r θ ≤ r^2*θ^2

variable {b q : Kernel} {r γ η θ : ℝ}

theorem basic_charge (d : ℕ) (b : Kernel) : Charge d b unitCost :=
  ⟨by unfold uncurry unitCost; fun_prop, by intros; unfold unitCost; positivity, fun _ => min_le_right _ _⟩

theorem log_charge (d : ℕ) (b : Kernel) : Charge d b logCost := by
  refine ⟨by unfold uncurry logCost; fun_prop,?_,?_⟩
  · intros; exact log_nonneg (le_add_of_nonneg_right (by positivity))
  · intro r θ _
    unfold logCost
    linarith [log_le_sub_one_of_pos (by positivity : 0 < 1+r^2*θ^2)]

theorem moment_charge (d : ℕ) (b : Kernel) (η : ℝ) : Charge d b (momentCost η) :=
  ⟨by unfold uncurry momentCost; fun_prop, by intros; unfold momentCost; positivity, fun _ => min_le_right _ _⟩

theorem Charge.at_r (h : Charge d b q) (r : ℝ) : Measurable (q r) :=
  h.meas.comp (measurable_const.prodMk measurable_id)

theorem Charge.int (h : Charge d b q) (a : AngularFamily d b) (hr : 0 < r) :
    Integrable (q r) (beta d (b r)) := by
  apply ((a.each _ hr).second.const_mul (r^2)).mono' (h.at_r r).aestronglyMeasurable
  exact Eventually.of_forall fun θ => by
    rw [Real.norm_eq_abs,abs_of_nonneg (h.pos hr)]; exact h.upper hr

theorem Charge.raw_meas (h : Charge d b q) (a : AngularFamily d b) (γ : ℝ) :
    Measurable (rawQ d b q γ) :=
  (measurable_id.pow_const γ).mul (a.integral_meas h.meas)

open Classical in
theorem Charge.tariff_meas (h : Charge d b q) (a : AngularFamily d b) (γ : ℝ) :
    Measurable (uncurry (tariff b q γ)) :=
  Measurable.ite (measurable_snd front_meas)
    ((measurable_fst.pow_const γ).mul (h.meas.mul a.meas)) measurable_const

theorem Charge.sphere (h : Charge d b q) (a : AngularFamily d b) (γ : ℝ)
    (hr : 0 < r) (k : Dir d) :
    (∫⁻ σ, ENNReal.ofReal (tariff b q γ r (arc (k,σ))) ∂surf d) =
      area d * ENNReal.ofReal (rawQ d b q γ r) := by
  have he (θ : ℝ) : ENNReal.ofReal (tariff b q γ r θ) =
      ENNReal.ofReal (r^γ) * (ENNReal.ofReal (q r θ) * foldB (b r) θ) := by
    by_cases ht : θ ∈ front
    · rw [tariff,if_pos ht,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (h.pos hr),
        foldB,indicator_of_mem ht]
    · simp [tariff,ht,foldB]
  simp_rw [he]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    beta_int a.dim (a.each _ hr).meas k (h.at_r _).ennreal_ofReal,rawQ,
    ENNReal.ofReal_mul (by positivity),ofReal_integral_eq_lintegral_ofReal (h.int a hr)
      (Eventually.of_forall fun θ => h.pos hr),mul_left_comm]

def invoice (P : ℝ → ℝ) (F : Phase d → ℝ≥0∞) :=
  ∫⁻ p, ENNReal.ofReal (P (radius p)) * F p

theorem Charge.integrate (h : Charge d b q) (a : AngularFamily d b) (γ : ℝ)
    {F : Phase d → ℝ≥0∞} (hF : Measurable F) :
    collisions (tariff b q γ) (fun z => F z.1) = area d * invoice (rawQ d b q γ) F := by
  haveI : NeZero d := ⟨by have := a.dim; omega⟩
  rw [collisions_polar (F:=fun z => F z.1) (h.tariff_meas a γ) (hF.comp measurable_fst),invoice,
    phase_lintegral (F:=fun p => ENNReal.ofReal (rawQ d b q γ (radius p)) * F p) (((h.raw_meas a γ).comp radius_cont.measurable).ennreal_ofReal.mul hF),
    ← lintegral_const_mul' _ _ (area_fin d)]
  refine lintegral_congr fun v => ?_
  simp only [radius_state]
  rw [← lintegral_const_mul' _ _ (area_fin d)]
  refine lintegral_congr fun r => ?_
  have hu : Measurable (fun θ => tariff b q γ r.val θ) :=
    (h.tariff_meas a γ).comp (measurable_const.prodMk measurable_id)
  rw [← lintegral_const_mul' _ _ (area_fin d),lintegral_prod _ (by
    exact ((hu.comp arc_cont.measurable).ennreal_ofReal.mul
      (hF.comp ((state_cont_right v r.val).measurable.comp measurable_fst))).aemeasurable)]
  apply lintegral_congr; intro k
  dsimp only
  rw [lintegral_mul_const _ (by exact (hu.comp (arc_cont.measurable.comp
    (measurable_const.prodMk measurable_id))).ennreal_ofReal),h.sphere a γ r.property k,mul_assoc]

end P23081.V3

