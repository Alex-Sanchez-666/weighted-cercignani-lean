import MixEntropy
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {g : Vel d → ℝ} {m e t c U : ℝ}
lemma mixture_entropy [NeZero d] (hg : Stats g m e) (ht : 1 ≤ t) (hc : 0 < c) (hu : c ≤ 1)
    (hs : c + m = 1) (hb : ∀ x, c * cool t x + g x ≤ U) :
    entropy (power 0) (c • cool t + g) ≤
      ENNReal.ofReal (d*log t + massFee d U*m + e) := by
  let a := c • (cool t (d:=d))
  let l := massFee d U-1
  let k := (d:ℝ)*log t
  let F := fun x => k*a x + l*g x + ‖x‖^2 * g x + maxwell x - a x
  have ha : Stats a (c*1) (c*(d/t^2)) :=
    (cool_stats (zero_lt_one.trans_le ht)).scaled hc.le
  have h₁ : Integrable (fun x => k*a x + l*g x) := (ha.int.const_mul k).add (hg.int.const_mul l)
  have h₂ : Integrable (fun x => k*a x + l*g x + ‖x‖^2 * g x) := h₁.add hg.eint
  have h₃ : Integrable (fun x => k*a x + l*g x + ‖x‖^2 * g x + maxwell x) := h₂.add M_int
  have hi : Integrable F := h₃.sub ha.int
  have he (x : Vel d) : maxwell x * phi ((a x + g x)/maxwell x) ≤ F x :=
    cool_entropy_density ht hc hu (hg.pos _) (hb x)
  have hF : 0 ≤ᶠ[ae volume] F :=
    Eventually.of_forall fun x => (mul_nonneg (maxwell_pos x).le
      (phi_nonneg (div_nonneg (add_nonneg (ha.pos x) (hg.pos x)) (maxwell_pos x).le))).trans (he x)
  rw [← Hfield_int]
  apply le_trans (b:=∫⁻ x, ENNReal.ofReal (F x))
  · exact lintegral_mono fun x => ENNReal.ofReal_le_ofReal (he x)
  rw [← ofReal_integral_eq_lintegral_ofReal hi hF]
  apply ENNReal.ofReal_le_ofReal
  unfold F
  rw [integral_sub h₃ ha.int,integral_add h₂ M_int,integral_add h₁ hg.eint,
    integral_add (ha.int.const_mul k) (hg.int.const_mul l),integral_const_mul,integral_const_mul,
    ha.mass,hg.mass,hg.energy,M_mass]
  have hk : 0 ≤ k := mul_nonneg (Nat.cast_nonneg _) (log_nonneg ht)
  unfold l
  change k * (c*1) + _ + _ + _ - _ ≤ k + _ + _
  linarith [mul_le_of_le_one_right hk hu]

end P23081.V3

