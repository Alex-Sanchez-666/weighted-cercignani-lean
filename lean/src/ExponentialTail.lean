import MomentSelection
import EnergyTight
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {P : ℝ → ℝ} {f : Vel d → ℝ} {a η : ℝ} {C K : ℝ≥0∞}

@[fun_prop] lemma expReturn_meas (hP : Profile P) (hf : Measurable f)
    (C K : ℝ≥0∞) (a η : ℝ) : Measurable (expReturn P f C K a η) := by
  have := hP.wt_meas
  unfold expReturn; fun_prop

lemma expReturn_int [NeZero d] (hP : Profile P) (hf : Measurable f) (a η : ℝ) (C K : ℝ≥0∞) :
    (∫⁻ p, expReturn P f C K a η p) =
      8 * ((K * moment a η f + C * broadRate d 0 0) * normCost f (wt P)) := by
  have hw := weighted_meas hf hP.wt_meas
  have h₁ := outer_meas (fuel_meas a η hf) hw
  have h₂ := outer_meas hw (broad_meas 0 0)
  unfold expReturn
  rw [lintegral_const_mul _ ((measurable_const.mul h₁).add (measurable_const.mul h₂)),
    lintegral_add_left (measurable_const.mul h₁),lintegral_const_mul _ h₁,lintegral_const_mul _ h₂,
    outer_int (fuel_meas a η hf) hw,outer_int hw (broad_meas 0 0),broad_total,normCost,
    show (∫⁻ v, fuel a η f v) = moment a η f from rfl]
  ring

lemma tail_le_cost (f : Vel d → ℝ) (W : ℝ → ℝ≥0∞) (R : ℝ) :
    tailCost f W R ≤ normCost f W := setLIntegral_le_lintegral _ _

variable {b : Kernel} {γ : ℝ}

theorem AngularFamily.moment_tail (a' : AngularFamily d b) (hA : Profile (rawA d b γ))
    (hQ : Profile (rawQ d b (momentCost η) γ))
    (ha : 0 < a) (hη : 0 < η) (hu : η ≤ 2) (B : ℝ) :
    ∃ R : ℝ, 1 ≤ R ∧ ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ {H₀ : ℝ} {f : Vel d → ℝ}, expGas H₀ a η B f →
      fund (rawQ d b (momentCost η) γ) R f (share f) ≤
        D * (diss (coupled γ b) f + normCost f (wt (rawA d b γ))) := by
  haveI : NeZero d := ⟨by have := a'.dim; omega⟩
  obtain ⟨L,hL⟩ := (eventually_L d).exists
  obtain ⟨C,_,hC,N,hN⟩ := hA.weights d
  obtain ⟨K,hK,hk⟩ := hA.moment_return d ha hη hu
  obtain ⟨T,_,hT,ht⟩ := hQ.close_real
  let U := toll d (ENNReal.ofReal (2/costSlope a))
  let S := K * ENNReal.ofReal B + C * broadRate d 0 0
  have hu' : U ≠ ⊤ := toll_fin a'.dim ENNReal.ofReal_ne_top
  have hs : S ≠ ⊤ := by unfold S broadRate; finiteness
  have hR : 1 ≤ 8*L := by linarith [hL.1]
  refine ⟨8*L,hR,2*T*(U+(ENNReal.ofReal (4*L^2)*C+8*S)),by finiteness,?_⟩
  intro H₀ f h
  have hf := h.1
  have hw := hN ⊤ L (8*L) hL.1 le_rfl
  have hg := share_choice hf.meas hf.pos ha hu hR
  have hh := (hg.transfer (costSlope_pos ha) a' (moment_charge d b η) hL le_rfl hf.pos
    (hk hw hL.1 le_rfl hf.pos) hw).bound a' (moment_charge d b η) hf.meas
    (burnt_meas hf.meas _ hg.meas) (upfront_meas hA hf.meas _ _ _) (expReturn_meas hA hf.meas _ _ _ _)
  rw [upfront_int hA hf,expReturn_int hA hf.meas] at hh
  refine (hf.fund_lower hg.meas (by linarith [hL.2.1]) hQ hT ht).trans
    ((mul_le_mul_of_nonneg_left hh (zero_le _)).trans ?_)
  have he : K * moment a η f + C * broadRate d 0 0 ≤ S :=
    add_le_add (mul_le_mul_of_nonneg_left h.2 (zero_le _)) le_rfl
  rw [mul_assoc (2*T) (U+_),add_mul (a:=U),add_mul (a:=ENNReal.ofReal (4*L^2)*C),mul_assoc 8 S]
  apply mul_le_mul_of_nonneg_left _ (zero_le _)
  exact add_le_add (mul_le_mul_of_nonneg_left le_self_add (zero_le _))
    (add_le_add (mul_le_mul_of_nonneg_left ((tail_le_cost _ _ _).trans le_add_self) (zero_le _))
      (mul_le_mul_of_nonneg_left (mul_le_mul he le_add_self (zero_le _) (zero_le _)) (zero_le _)))

end P23081.V3

