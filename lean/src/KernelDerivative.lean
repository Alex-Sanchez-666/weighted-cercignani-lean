import KernelApprox
import KernelTangent
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

open Metric
open scoped ContDiff
variable {e : ℝ} {p : Phase d}

lemma generator_sub (i j : Fin d) (p x : Phase d) :
    generator i j (p-x) = generator i j p - generator i j x := by
  simp only [generator,Prod.fst_sub,Prod.snd_sub,PiLp.sub_apply,sub_smul]
  abel

lemma kernel_test (he : 0 < e) (p : Phase d) :
    ContDiff ℝ ∞ (fun x => phaseKernel he (p-x)) :=
  (kernel_smooth d he).comp (contDiff_const.sub contDiff_id)

lemma kernel_field (he : 0 < e) (p x : Phase d) (i j : Fin d) :
    classicalField (fun z => phaseKernel he (p-z)) i j x =
      -fderiv ℝ (phaseKernel he) (p-x) (generator i j p) := by
  let A := fderiv ℝ (phaseKernel he) (p-x)
  have h : A (generator i j p) - A (generator i j x) = 0 := by
    rw [← map_sub,← generator_sub]; exact kernel_tangent he (p-x) i j
  have hf := (kernel_smooth d he).differentiable (by simp)
  have hi := (hf (p-x)).hasFDerivAt.comp x
    ((hasFDerivAt_const (𝕜:=ℝ) p x).sub (hasFDerivAt_id x))
  change fderiv ℝ (phaseKernel he ∘ (fun z => p-z)) x (generator i j x) =
    -A (generator i j p)
  rw [hi.fderiv,sub_eq_zero.mp h]
  simp [A]

lemma regular_smooth (he : 0 < e) {F : Phase d → ℝ} (hf : LocallyIntegrable F) :
    ContDiff ℝ 1 (regularize he F) :=
  (kernel_compact he).contDiff_convolution_right (n:=1) (ContinuousLinearMap.mul ℝ ℝ) hf
    ((kernel_smooth d he).of_le (by simp))

lemma regular_gradient (he : 0 < e) {F : Phase d → ℝ} (hf : LocallyIntegrable F)
    (p w : Phase d) : fderiv ℝ (regularize he F) p w =
    ∫ x, F x * fderiv ℝ (phaseKernel he) (p-x) w := by
  let L := ContinuousLinearMap.mul ℝ ℝ
  have hs : ContDiff ℝ 1 (phaseKernel (d:=d) he) := (kernel_smooth d he).of_le (by simp)
  have hi := (kernel_compact he).hasFDerivAt_convolution_right L hf hs p
  change fderiv ℝ (convolution F (phaseKernel he) L volume) p w = _
  rw [hi.fderiv,convolution_precompR_apply L hf ((kernel_compact he).fderiv ℝ)
    (hs.continuous_fderiv le_rfl)]
  rfl

end P23081.V3

