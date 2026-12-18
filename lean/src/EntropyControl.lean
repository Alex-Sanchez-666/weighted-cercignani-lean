import TranslateProducts
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

def Hfield (f : Vel d → ℝ) (v : Vel d) :=
  ENNReal.ofReal (maxwell v * phi (f v / maxwell v))

def trimmed (f : Vel d → ℝ) (A : ℝ) (v : Vel d) :=
  min (dens f v) (ENNReal.ofReal A)

variable {f : Vel d → ℝ} {H₀ t : ℝ}

@[fun_prop] lemma Hfield_meas (hf : Measurable f) : Measurable (Hfield f) := by
  unfold Hfield phi; fun_prop

@[fun_prop] lemma trimmed_meas (hf : Measurable f) (A : ℝ) : Measurable (trimmed f A) :=
  (dens_meas hf).min measurable_const

lemma Hfield_int (f : Vel d → ℝ) : (∫⁻ v, Hfield f v) = entropy (power 0) f := by
  simp [entropy,power,Hfield]

lemma maxwell_one (v : Vel d) : maxwell v ≤ 1 :=
  (maxwell_upper v).trans (Real.exp_le_one_iff.mpr (by nlinarith))

lemma entropy_support (_ht : 0 < t) (v : Vel d) (h : exp (1+t) ≤ f v) :
    t*f v ≤ maxwell v * phi (f v / maxwell v) := by
  have hp := maxwell_pos v
  have hx := (exp_pos _).trans_le h
  have hh := log_le_log (exp_pos _) (h.trans
    ((le_div_iff₀ hp).mpr (mul_le_of_le_one_right hx.le (maxwell_one v))))
  rw [log_exp] at hh
  rw [phi,mul_add,mul_sub,← mul_assoc,mul_div_cancel₀ _ hp.ne']
  nlinarith [mul_le_mul_of_nonneg_left hh hx.le]

lemma trim_point (ht : 0 < t) (v : Vel d) (f : Vel d → ℝ) :
    dens f v ≤ trimmed f (exp (1+t)) v + ENNReal.ofReal t⁻¹ * Hfield f v := by
  rcases le_total (f v) (exp (1+t)) with h|h
  · exact le_add_right (le_min le_rfl (ENNReal.ofReal_le_ofReal h))
  apply le_add_left
  rw [Hfield,← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [← div_eq_inv_mul,le_div_iff₀ ht,mul_comm]
  exact entropy_support ht v h

theorem Gas.trim (hf : Gas H₀ f) (ht : 0 < t) (S : Set (Vel d)) :
    (∫⁻ v in S, dens f v) ≤ (∫⁻ v in S, trimmed f (exp (1+t)) v) +
      ENNReal.ofReal (H₀/t) := by
  have hh := lintegral_mono (μ:=volume.restrict S) (fun v => trim_point ht v f)
  rw [lintegral_add_left (trimmed_meas hf.meas _),lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hh
  refine hh.trans (add_le_add le_rfl ?_)
  rw [div_eq_inv_mul,ENNReal.ofReal_mul (by positivity)]
  apply mul_le_mul_of_nonneg_left _ (zero_le _)
  exact (setLIntegral_le_lintegral _ _).trans ((Hfield_int _).le.trans hf.capH)

theorem Gas.uniform (hf : Gas H₀ f) (ht : 0 < t) (S : Set (Vel d)) :
    (∫⁻ v in S, dens f v) ≤ volume S * ENNReal.ofReal (exp (1+t)) + ENNReal.ofReal (H₀/t) := by
  refine (hf.trim ht S).trans (add_le_add ?_ le_rfl)
  rw [mul_comm,← setLIntegral_const]
  exact lintegral_mono fun _ => min_le_right _ _

end P23081.V3

