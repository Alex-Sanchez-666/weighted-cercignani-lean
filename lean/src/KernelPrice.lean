import KernelSquare
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

open Metric
open scoped ContDiff
variable {e : ℝ} {p : Phase d}

variable {F : Phase d → ℝ} {H : LandField d}

lemma kernel_total (he : 0 < e) (x : Phase d) :
    (∫⁻ p, ENNReal.ofReal (phaseKernel he (p-x))) = 1 := by
  have hh : (∫ p, phaseKernel he (p-x)) = 1 := by
    simp only [sub_eq_add_neg,add_comm _ (-x),integral_add_left_eq_self,kernel_mass]
  have hi : Integrable (fun p => phaseKernel he (p-x)) :=
    integrable_of_integral_eq_one hh
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => kernel_pos he _),
    hh,ENNReal.ofReal_one]

theorem regular_estimate (he : 0 < e) (hf : LocallyIntegrable F) (h : LandRep F H)
    {γ Γ : ℝ} (hg : γ ∈ Icc 0 Γ) :
    trimmedCost (4*e) γ (classicalField (regularize he F)) ≤
      ENNReal.ofReal (2^Γ) * landCost γ H := by
  let g := fun x => kinetic γ (radius x) * fieldCost H x
  have hm : Measurable g := by
    apply Measurable.mul _ h.field_meas
    unfold kinetic; fun_prop
  let k := fun p x => ENNReal.ofReal (phaseKernel he (p-x)) * g x
  have hk : Measurable (uncurry k) :=
    (((kernel_smooth d he).continuous.comp
      (continuous_fst.sub continuous_snd)).measurable.ennreal_ofReal).mul (hm.comp measurable_snd)
  calc
    _ ≤ ∫⁻ p in beyond d (4*e), ENNReal.ofReal (2^Γ) * ∫⁻ x, k p x :=
      setLIntegral_mono' (beyond_meas _ _) fun _ hp => kernel_price he hf h hp hg
    _ ≤ ∫⁻ p, ENNReal.ofReal (2^Γ) * ∫⁻ x, k p x := setLIntegral_le_lintegral _ _
    _ = _ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_lintegral_swap (f:=k) hk.aemeasurable]
      congr 1
      refine lintegral_congr fun x => ?_
      unfold k
      have hh : Measurable (fun p => ENNReal.ofReal (phaseKernel he (p-x))) :=
        ((kernel_smooth d he).continuous.comp
          (continuous_id.sub continuous_const)).measurable.ennreal_ofReal
      rw [lintegral_mul_const _ hh,kernel_total,one_mul]

end P23081.V3

