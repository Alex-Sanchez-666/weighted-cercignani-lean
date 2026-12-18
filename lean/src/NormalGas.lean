import MaxwellEnergy
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {f : Vel d → ℝ}

lemma FiniteTwo.sub {g : Vel d → ℝ} (h : FiniteTwo f) (k : FiniteTwo g) : FiniteTwo (f-g) := by
  unfold FiniteTwo at *
  simpa only [Pi.sub_apply,sub_mul] using h.sub k

lemma FiniteTwo.inner (hf : FiniteTwo f) (b : Vel d) : Integrable (fun v => ⟪b,v⟫ * f v) := by
  simpa only [quad,zero_add,zero_mul,add_zero,mul_comm] using hf.test 0 b 0

lemma M_first (b : Vel d) : ∫ v, ⟪b,v⟫ * maxwell v = 0 := by
  have h := integral_neg_eq_self (fun v => ⟪b,v⟫ * maxwell v) volume
  simp only [inner_neg_right,maxwell,norm_neg,neg_mul,integral_neg] at h
  unfold maxwell
  linarith

lemma Gas.first {H₀ : ℝ} (hf : Gas H₀ f) (b : Vel d) : ∫ v, ⟪b,v⟫ * f v = 0 := by
  have hi := integral_inner (𝕜:=ℝ) hf.momInt b
  simpa only [real_inner_smul_right,mul_comm,hf.mom,inner_zero_right] using hi

structure NormalGas (f : Vel d → ℝ) : Prop where
  meas : Measurable f
  massInt : Integrable f
  mass : ∫ v, f v = 1
  first : ∀ b : Vel d, ∫ v, ⟪b,v⟫ * f v = 0
  energyInt : Integrable (fun v => ‖v‖^2 * f v)
  energy : ∫ v, ‖v‖^2 * f v = (d:ℝ)

theorem Gas.normal {H₀ : ℝ} (hf : Gas H₀ f) : NormalGas f :=
  ⟨hf.meas,hf.massInt,hf.mass,hf.first,hf.energyInt,hf.energy⟩

theorem M_normal [NeZero d] : NormalGas (maxwell (d:=d)) :=
  ⟨maxwell_cont.measurable,M_int,M_mass d,M_first,M_power 2,M_energy⟩

lemma NormalGas.finite (h : NormalGas f) : FiniteTwo f := FiniteTwo.of_energy h.massInt h.energyInt

theorem NormalGas.evaluate (h : NormalGas f) (a : ℝ) (b : Vel d) (c : ℝ) :
    ∫ v, f v * quad a b c v = a + c*d := by
  have hh (x : Vel d) : f x * quad a b c x = a * f x + ⟪b,x⟫ * f x + c * (‖x‖^2 * f x) := by
    unfold quad; ring
  simp_rw [hh]
  have h₁ : Integrable (fun x => a * f x) := h.massInt.const_mul a
  have h₂ : Integrable (fun x => ⟪b,x⟫ * f x) := h.finite.inner b
  have h₃ : Integrable (fun x => c * (‖x‖^2 * f x)) := h.energyInt.const_mul c
  have h₄ : Integrable (fun x => a * f x + ⟪b,x⟫ * f x) := h₁.add h₂
  rw [integral_add h₄ h₃,integral_add h₁ h₂,integral_const_mul,integral_const_mul,h.mass,h.first,h.energy]
  ring

theorem NormalGas.free [NeZero d] (h : NormalGas f) : MomentFree (f-maxwell) := by
  refine ⟨h.meas.sub maxwell_cont.measurable,h.finite.sub M_finite,?_⟩
  intro a b c
  simp only [Pi.sub_apply,sub_mul,integral_sub (h.finite.test _ _ _) (M_finite.test _ _ _),
    h.evaluate, M_normal.evaluate, sub_self]

end P23081.V3

