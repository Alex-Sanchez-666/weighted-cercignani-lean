import SingleFlight
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {γ : ℝ} {b : Kernel} {f : Vel d → ℝ} {F : Phase d → ℝ≥0∞}

def Charged (f : Vel d → ℝ) (F : Phase d → ℝ≥0∞) :=
  ∀ {p p' : Phase d} {r θ : ℝ}, Flight p p' r θ →
    changeLog f (p,p') ≤ ENNReal.ofReal (unitCost r θ) * (F p + F p')

theorem Charged.upper (h : Charged f F) (a : AngularFamily d b) (hf : Measurable f)
    (hF : Measurable F) (γ : ℝ) :
    diss (coupled γ b) f ≤ area d * invoice (rawA d b γ) F := by
  haveI : NeZero d := ⟨by have := a.dim; omega⟩
  let B := tariff b unitCost γ
  have h1 : Measurable (fun z : Event d => F z.1) := hF.comp measurable_fst
  have h2 : Measurable (fun z : Event d => F z.2) := hF.comp measurable_snd
  have t := basic_charge d b
  have hb : Measurable (uncurry B) := t.tariff_meas a γ
  have he : collisions (coupled γ b) (changeLog f) ≤
      collisions B (fun z => F z.1 + F z.2) := by
    rw [collisions_eq (a.coupled_meas γ) (changeLog_meas hf),
      collisions_eq hb (h1.add h2)]
    apply lintegral_mono
    rintro ⟨v,r,k,σ⟩
    by_cases ht : arc (k,σ) ∈ front
    · have hs := h (flight_of_state v r k σ ht)
      have hr : 0 < r.val := r.property
      have hn := Real.rpow_nonneg hr.le γ
      have hu := mul_le_mul_of_nonneg_left hs
        (zero_le (ENNReal.ofReal (r.val^γ) * ENNReal.ofReal (b r.val (arc (k,σ)))))
      simp only [integrand,B,tariff,coupled,product,if_pos ht,if_pos ht.2,event,
        ENNReal.ofReal_mul hn,ENNReal.ofReal_mul (t.pos hr)]
      convert hu using 1; ac_rfl
    by_cases ht' : arc (k,σ) ≤ π/2
    · have hz : arc (k,σ) = 0 := le_antisymm
        (le_of_not_gt fun hp => ht ⟨hp,ht'⟩) (arc_range _ _).1
      have he' := arc_equal hz
      subst σ
      simp [integrand,event,changeLog,jump]
    simp [integrand,coupled,product,ht']
  have hu : collisions B (fun z : Event d => F z.2) = collisions B (fun z => F z.1) :=
    collision_reversal hb (F:=fun z => F z.1) (hF.comp measurable_fst)
  rw [collision_sum hb h1 h2,hu,← two_mul] at he
  unfold B at he
  rw [
    t.integrate a γ hF] at he
  rw [diss_eq, ENNReal.inv_mul_le_iff (by norm_num) (by norm_num)]
  change collisions (coupled γ b) (changeLog f) ≤ 2 * (area d * invoice (rawA d b γ) F) at he
  exact he.trans (mul_le_mul_of_nonneg_right (by norm_num : (2:ℝ≥0∞) ≤ 4) (zero_le _))

end P23081.V3

