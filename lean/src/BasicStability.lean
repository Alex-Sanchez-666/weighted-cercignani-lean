import ProfileMoment
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

def fixedClass (B : Kernel) (Y : Set (Density d)) : Regime d :=
  fun b f => b = B ∧ f ∈ Y

variable {b : Kernel} {γ H₀ a η M : ℝ} {Y : Set (Density d)}

theorem AngularFamily.weighted_bound (h : AngularFamily d b) (hp : Profile (rawA d b γ))
    (hy : ∀ f ∈ Y, Gas H₀ f) :
    WeightedBound (fixedClass (coupled γ b) Y) (rawA d b γ) := by
  obtain ⟨C,hC,R,_,hc⟩ := h.a_tail hp
  obtain ⟨A,hA,ha⟩ := local_control d R
  refine ⟨C*(1+A),by finiteness,fun {B f} hf => ?_⟩
  obtain ⟨rfl,hf⟩ := hf
  refine (hc (hy f hf)).trans ((mul_le_mul_of_nonneg_left (add_le_add le_rfl (ha f))
    (zero_le _)).trans ?_)
  rw [mul_assoc C, add_mul,one_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add le_self_add
    (mul_le_mul_of_nonneg_left le_add_self (zero_le _))) (zero_le _)

theorem AngularFamily.exp_stable (h : AngularFamily d b) (hp : Profile (rawA d b γ))
    (ha : 0 < a) (hη : 0 < η) (H₀ M : ℝ) {C : ℝ≥0∞} {s : ℝ}
    (hc : C ≠ ⊤) (hr : RotationBound d s (coupled γ b) C) :
    StrongStable (fixedClass (coupled γ b) {f : Density d | expGas H₀ a η M f}) (rawA d b γ) := by
  letI : NeZero d := ⟨by have := h.dim; omega⟩
  have hy : ∀ f ∈ {f : Vel d → ℝ | expGas H₀ a η M f}, Gas H₀ f := fun _ h => h.1
  refine stability_from_split (γ:=s) (H₀:=H₀) (fun hx => hx.2.1) hc ?_ ?_ hp (h.weighted_bound hp hy)
    (exp_partition (H₀:=H₀) (B':=M) ha hη (fun hx => hx.2))
  · intro B f hx
    rw [hx.1]
    exact hr
  · intro B f hx _
    exact exp_tight_lift ha hη (fun n => (hx n).2)

end P23081.V3

