import EntropyConvention
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {f : Vel d → ℝ} {H₀ : ℝ}

def OriginalGas (H₀ : ℝ) (f : Vel d → ℝ) : Prop :=
  2 ≤ d ∧ 0 < H₀ ∧ Measurable f ∧ (∀ x, 0 ≤ f x) ∧
  (∫ x, f x) = 1 ∧ (∫ x, f x • x) = (0 : Vel d) ∧
  (∫ x, ‖x‖^2 * f x) = (d:ℝ) ∧ Integrable (signedInfo f) ∧ (∫ x, signedInfo f x) ≤ H₀

theorem gas_iff_original : Gas H₀ f ↔ OriginalGas H₀ f := by
  constructor
  · intro h
    exact ⟨h.dim,h.cap,h.meas,h.pos,h.mass,h.mom,h.energy,h.signed_info.1,h.signed_info.2.2.2⟩
  rintro ⟨hd,h₀,hm,hp,h₁,h₂,h₃,hi,hc⟩
  haveI : NeZero d := ⟨by omega⟩
  have hx : (d:ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne d)
  have hs : Stats f 1 (d:ℝ) :=
    ⟨hm,hp,by by_contra hh; exact (h₁.trans_ne one_ne_zero) (integral_undef hh),h₁,
      by by_contra hh; exact (h₃.trans_ne hx) (integral_undef hh),h₃⟩
  refine ⟨hd,h₀,hm,hp,hs.int,h₁,hs.momentum,h₂,hs.eint,h₃,?_⟩
  have he : (∫⁻ x, ENNReal.ofReal (compensated f x)) = entropy (power 0) f := Hfield_int f
  have hj : Integrable (compensated f) := by
    rw [show compensated f = fun x => signedInfo f x - f x + maxwell x from
      funext (compensated_id f)]
    exact (hi.sub hs.int).add M_int
  rw [← he,← ofReal_integral_eq_lintegral_ofReal hj (Eventually.of_forall (compensated_pos hp))]
  simp only [compensated_id]
  rw [integral_add (f:=fun x => signedInfo f x - f x) (hi.sub hs.int) M_int,integral_sub hi hs.int,h₁,M_mass,sub_add_cancel]
  exact ENNReal.ofReal_le_ofReal hc

end P23081.V3

