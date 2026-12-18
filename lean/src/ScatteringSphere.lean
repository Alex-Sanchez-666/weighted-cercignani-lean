import KernelIntegral
open MeasureTheory Real Set Filter
namespace P23081
noncomputable def afterPlus (z : SpherePhase) := (1/2 : ℝ) • (z.1.1+z.1.2+z.2)
noncomputable def afterMinus (z : SpherePhase) := (1/2 : ℝ) • (z.1.1+z.1.2-z.2)

noncomputable def entropyPair (K : Kernel) (f : R3 → ℝ) (z : SpherePhase) :=
  ‖z.1.1-z.1.2‖^K.γ * diss (f z.1.1*f z.1.2) (f (afterPlus z)*f (afterMinus z))

noncomputable def formPair (K : Kernel) (g : R3 → ℝ) (z : SpherePhase) :=
  M z.1.1*M z.1.2*‖z.1.1-z.1.2‖^K.γ *
    ((g (afterPlus z)+g (afterMinus z)-g z.1.1-g z.1.2)^2/4)

noncomputable def sphereD (K : Kernel) (f : R3 → ℝ) :=
  ∫ z, sphereKernel K (entropyPair K f) z ∂sphereBase
noncomputable def sphereQ (K : Kernel) (g : R3 → ℝ) :=
  ∫ z, sphereKernel K (formPair K g) z ∂sphereBase

theorem postShift (z : Phase) :
    let w := outgoing (z.1.1-z.1.2) z.2.1 z.2.2
    afterPlus (z.1,w) = z.1.1+jump z ∧ afterMinus (z.1,w) = z.1.2-jump z := by
  simp only [afterPlus,afterMinus,jump,shift]
  constructor <;> module

theorem postDiagonal (x : R3) :
    afterPlus ((x,x),0) = x ∧ afterMinus ((x,x),0) = x := by
  simp only [afterPlus,afterMinus]
  constructor <;> module

theorem postExchange (p : R3 × R3) (w : R3) :
    afterPlus (p,-w) = afterMinus (p,w) ∧ afterMinus (p,-w) = afterPlus (p,w) := by
  simp [afterPlus,afterMinus,sub_eq_add_neg]

variable {f : R3 → ℝ}
theorem entropyPairMeas (K : Kernel) (hf : Measurable f) : Measurable (entropyPair K f) := by
  unfold entropyPair diss afterPlus afterMinus
  fun_prop

theorem formPairMeas (K : Kernel) (hf : Measurable f) : Measurable (formPair K f) := by
  have hm : Measurable M := by unfold M gaussian; fun_prop
  unfold formPair afterPlus afterMinus
  fun_prop

theorem entropyExchange (K : Kernel) (f : R3 → ℝ) (p : R3 × R3) (w : R3) :
    entropyPair K f (p,-w) = entropyPair K f (p,w) := by
  simp only [entropyPair,(postExchange p w).1,(postExchange p w).2,mul_comm (f (afterMinus _))]

theorem formExchange (K : Kernel) (f : R3 → ℝ) (p : R3 × R3) (w : R3) :
    formPair K f (p,-w) = formPair K f (p,w) := by
  simp only [formPair,(postExchange p w).1,(postExchange p w).2,add_comm (f (afterMinus _))]

theorem entropyDiagonal (K : Kernel) (f : R3 → ℝ) (x : R3) :
    entropyPair K f ((x,x),0) = 0 := by
  simp [entropyPair,(postDiagonal x).1,(postDiagonal x).2,diss]

theorem formDiagonal (K : Kernel) (f : R3 → ℝ) (x : R3) :
    formPair K f ((x,x),0) = 0 := by
  simp [formPair,(postDiagonal x).1,(postDiagonal x).2]
end P23081
