import CreatedRate
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

def signedInfo (f : Density d) (x : Vel d) :=
  f x * log (f x / maxwell x)

def compensated (f : Density d) (x : Vel d) :=
  maxwell x * phi (f x / maxwell x)

variable {H₀ : ℝ} {f : Vel d → ℝ}

lemma compensated_pos (hf : ∀ x, 0 ≤ f x) (x : Vel d) :
    0 ≤ compensated f x :=
  mul_nonneg (maxwell_pos x).le (phi_nonneg (div_nonneg (hf x) (maxwell_pos x).le))

lemma compensated_id (f : Density d) (x : Vel d) :
    compensated f x = signedInfo f x - f x + maxwell x := by
  unfold compensated signedInfo phi
  rw [mul_add,mul_sub,← mul_assoc,mul_div_cancel₀ _ (maxwell_pos x).ne',mul_one]

theorem Gas.signed_info (h : Gas H₀ f) :
    Integrable (signedInfo f) ∧
    entropy (power 0) f = ENNReal.ofReal (∫ x, signedInfo f x) ∧
    (∫ x, signedInfo f x) ∈ Icc 0 H₀ := by
  have hd := h.dim
  haveI : NeZero d := ⟨by omega⟩
  have hp : ∀ᵐ x ∂volume, 0 ≤ compensated f x := Eventually.of_forall (compensated_pos h.pos)
  have he : (∫⁻ x, ENNReal.ofReal (compensated f x)) = entropy (power 0) f := Hfield_int f
  have hi : Integrable (compensated f) := by
    have ht : (∫⁻ x, Hfield f x) ≠ ⊤ :=
      (he.trans_lt (lt_of_le_of_lt h.capH ENNReal.ofReal_lt_top)).ne
    have hu := integrable_toReal_of_lintegral_ne_top (Hfield_meas h.meas).aemeasurable ht
    refine hu.congr (Eventually.of_forall fun x => ?_)
    exact ENNReal.toReal_ofReal (compensated_pos h.pos _)
  have hx : signedInfo f = fun x => compensated f x + f x - maxwell x := by
    ext x; rw [compensated_id]; ring
  have hu : Integrable (signedInfo f) := by
    rw [hx]; exact (hi.add h.massInt).sub M_int
  have hm : (∫ x, signedInfo f x) = ∫ x, compensated f x := by
    rw [hx,integral_sub (f:=fun x => compensated f x + f x) (hi.add h.massInt) M_int,integral_add hi h.massInt,h.mass,M_mass]
    ring
  rw [hm]
  rw [← ofReal_integral_eq_lintegral_ofReal hi hp] at he
  exact ⟨hu,he.symm,integral_nonneg_of_ae hp,
    (ENNReal.ofReal_le_ofReal_iff h.cap.le).mp (he.le.trans h.capH)⟩

end P23081.V3

