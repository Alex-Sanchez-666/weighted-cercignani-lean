import CollisionCharge
import CollisionParams
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {b q : Kernel} {F G Z : Phase d → ℝ≥0∞} {f : Vel d → ℝ} {γ : ℝ} {C : ℝ≥0∞}

def scaleBack (P : ℝ → ℝ) (G : Phase d → ℝ≥0∞) (p : Phase d) :=
  (ENNReal.ofReal (P (radius p)))⁻¹ * G p

theorem scaleBack_meas {P : ℝ → ℝ} (hP : Measurable P) (hG : Measurable G) :
    Measurable (scaleBack P G) := by unfold scaleBack; fun_prop

theorem invoice_le {P : ℝ → ℝ} (G : Phase d → ℝ≥0∞) :
    invoice P (scaleBack P G) ≤ ∫⁻ p, G p := by
  apply lintegral_mono; intro p
  simp only [scaleBack,← mul_assoc]
  exact mul_le_of_le_one_left' (ENNReal.mul_inv_le_one _)

def Budget (b q : Kernel) (γ : ℝ) (f : Vel d → ℝ) (F G Z : Phase d → ℝ≥0∞) (C : ℝ≥0∞) :=
  ∀ (v : Vel d) (r : Radius) (k σ : Dir d), arc (k,σ) ∈ front →
    ENNReal.ofReal (q r.val (arc (k,σ))) * F (state v r.val k) ≤
      C * changeLog f (state v r.val k,state v r.val σ) +
      ENNReal.ofReal (unitCost r.val (arc (k,σ))) *
        ((ENNReal.ofReal (rawA d b γ r.val))⁻¹ * (G (state v r.val k) + Z (state v r.val σ)))

theorem Budget.point (h : Budget b q γ f F G Z C) (a : AngularFamily d b)
    (t : Charge d b q) (x : Params d) :
    integrand (tariff b q γ) (fun z => F z.1) x ≤
    C * integrand (coupled γ b) (changeLog f) x +
      (integrand (tariff b unitCost γ) (fun z => scaleBack (rawA d b γ) G z.1) x +
       integrand (tariff b unitCost γ) (fun z => scaleBack (rawA d b γ) Z z.2) x) := by
  rcases x with ⟨v,r,k,σ⟩
  by_cases ha : arc (k,σ) ∈ front
  · have hr : 0 < r.val := r.property
    have he := mul_le_mul_of_nonneg_left (h v r k σ ha)
      (zero_le (ENNReal.ofReal (r.val^γ * b r.val (arc (k,σ)))))
    have hb : 0 ≤ b r.val (arc (k,σ)) := (a.each _ hr).nonneg _ ha
    simp only [integrand,tariff,if_pos ha,event,scaleBack,radius_state,coupled,product,if_pos ha.2,
      ENNReal.ofReal_mul (t.pos hr),ENNReal.ofReal_mul ((basic_charge d b).pos hr),
      ENNReal.ofReal_mul (Real.rpow_pos_of_pos hr γ).le]
    rw [ENNReal.ofReal_mul (Real.rpow_pos_of_pos hr γ).le] at he
    simp only [mul_add] at he
    convert he using 1 <;> ac_rfl
  · simp only [integrand,tariff,if_neg ha,ENNReal.ofReal_zero,zero_mul]; exact zero_le _

end P23081.V3

