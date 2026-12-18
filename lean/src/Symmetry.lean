import ShellJump
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
open MeasureTheory Set Real Filter Topology Submodule
namespace P23081

theorem swapReflection (u : R3) (t p : ℝ) :
    ∃ T : R3 ≃ₗᵢ[ℝ] R3, T u = u + (2:ℝ) • shift u t p ∧ T (shift u t p) = -shift u t p := by
  let w := outgoing u t p
  let T := (Submodule.span ℝ ({u-w} : Set R3))ᗮ.reflection
  have h : ‖u‖ = ‖w‖ := by
    have hsq : ‖w‖^2 = ‖u‖^2 := out_sq u t p
    nlinarith [norm_nonneg u,norm_nonneg w]
  have he : T u = w := reflection_sub h
  have hf : T w = u := by
    calc
      T w = T (T u) := congrArg T he.symm
      _ = u := reflection_reflection _ _
  refine ⟨T,?_,?_⟩
  · rw [he,shift,smul_smul,show (2:ℝ)*(1/2)=1 by norm_num,one_smul,add_sub_cancel]
  · change T ((1/2:ℝ) • (w-u)) = -((1/2:ℝ) • (w-u))
    rw [map_smul,map_sub,hf,he,← smul_neg,neg_sub]

abbrev Four := ℝ → ℝ → ℝ → ℝ → ℝ
noncomputable def radialTerm (K : Kernel) (F : Four) (z : Phase) :=
  weight K z * F ‖z.1.1‖ ‖z.1.2‖ ‖z.1.1+jump z‖ ‖z.1.2-jump z‖

noncomputable def fiber (K : Kernel) (F : Four) (u : R3) (a : ℝ × ℝ) (x : R3) :=
  radialTerm K F ((x,x-u),a)

theorem fiberFormula (K : Kernel) (F : Four) (u : R3) (a : ℝ × ℝ) (x : R3) :
    fiber K F u a x = M x*M (x-u)*‖u‖^K.γ * |folded K.b a.1| *
      F ‖x‖ ‖x-u‖ ‖x+shift u a.1 a.2‖ ‖x-u-shift u a.1 a.2‖ := by
  simp [fiber,radialTerm,weight,jump]

theorem reverseFiber (K : Kernel) (F : Four) (u : R3) (a : ℝ × ℝ) :
    (∫ x, fiber K F u a x) = ∫ x, fiber K (fun r s v w => F v w r s) u a x := by
  obtain ⟨T,hu,hj⟩ := swapReflection u a.1 a.2
  let j := shift u a.1 a.2
  have hT : T j = -j := hj
  rw [← integral_sub_right_eq_self (fiber K F u a) j,
    ← T.measurePreserving.integral_comp T.toHomeomorph.measurableEmbedding]
  apply integral_congr_ae
  filter_upwards with x
  have h₁ : T x-j = T (x+j) := by rw [map_add,hT,sub_eq_add_neg]
  have h₂ : T x-j-u = T (x-u-j) := by
    rw [map_sub,map_sub,hu,hT,two_smul]
    change T x-j-u = T x-(u+(j+j))- -j
    abel
  have h₃ : T x-j-u-j = T (x-u) := by
    rw [map_sub,hu,two_smul]
    change T x-j-u-j = T x-(u+(j+j))
    abel
  have hb : M (x+j) * M (x-u-j) = M x*M (x-u) := by
    simpa [j] using balance x (x-u) a.1 a.2
  have hm (w : R3) : M (T w) = M w := by simp [M]
  rw [fiberFormula,fiberFormula]
  rw [show shift u a.1 a.2 = j by rfl,sub_add_cancel,h₃,h₂,h₁,hm,hm,T.norm_map,T.norm_map,T.norm_map,T.norm_map,hb]

theorem exchangeFiber (K : Kernel) (F : Four) (u : R3) (a : ℝ × ℝ) :
    (∫ x, fiber K F u a x) = ∫ x, fiber K (fun r s v w => F s r w v) u a x := by
  rw [← integral_sub_left_eq_self (fiber K F u a) volume u]
  apply integral_congr_ae
  filter_upwards with x
  rw [fiberFormula,fiberFormula]
  let j := shift u a.1 a.2
  have h₁ : u-x+j = -(x-u-j) := by abel
  have h₂ : u-x-u-j = -(x+j) := by abel
  have h₃ : u-x-u = -x := by abel
  change M (u-x)*M (u-x-u)*_ * _ * F _ _ ‖u-x+j‖ ‖u-x-u-j‖ = _
  rw [h₁,h₂,h₃,← neg_sub x u]
  simp only [M,norm_neg]
  rw [mul_comm (gaussian ‖x-u‖)]
end P23081
