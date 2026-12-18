import SliceLower
import ReversalTotal
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {f g : Vel d → ℝ} {H₀ γ c L R : ℝ} {b q : Kernel} {B : Vel d → ℝ≥0∞}

theorem tail_mono {r s : ℝ} (h : r ≤ s) (f : Vel d → ℝ) (W : ℝ → ℝ≥0∞) :
    tailCost f W s ≤ tailCost f W r :=
  lintegral_mono_set (fun _ hv => lt_of_le_of_lt h hv)

lemma bill_compare (C K U V M a b e t : ℝ≥0∞) (ht : t ≤ b) :
    2*K*(U*a + (V*C*t + 8*(C*(b*M)+e))) ≤
    2*K*(U+(V*C+8*(C*M+1)))*(a+b+e) := by
  rw [mul_assoc (2*K) _ (a+b+e),add_mul (a:=U),add_mul (a:=V*C),mul_assoc 8,add_mul (a:=C*M),one_mul]
  apply mul_le_mul_of_nonneg_left _ (zero_le _)
  refine add_le_add (mul_le_mul_of_nonneg_left (le_self_add.trans le_self_add) (zero_le _))
    (add_le_add (mul_le_mul_of_nonneg_left (ht.trans (le_add_self.trans le_self_add)) (zero_le _))
    (mul_le_mul_of_nonneg_left (add_le_add ?_ le_add_self) (zero_le _)))
  rw [mul_comm b M,← mul_assoc]
  exact mul_le_mul_of_nonneg_left (le_add_self.trans le_self_add) (zero_le _)


theorem AngularFamily.transfer (a : AngularFamily d b) (t : Charge d b q)
    (hA : Profile (rawA d b γ)) (hQ : Profile (rawQ d b q γ)) (hL : admissibleL d L)
    (hc : 0 < c) (hc' : c ≤ 1/2048) {M : ℝ≥0∞} (hm : M ≠ ⊤) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∃ N : ℕ, ∀ R : ℝ, 8*L ≤ R →
    ∀ {H₀ : ℝ} {f g : Vel d → ℝ} {B : Vel d → ℝ≥0∞}, Gas H₀ f → Measurable B →
    (∫⁻ v, B v) ≤ M → Selection q c R f g → Covered q c L f B →
      fund (rawQ d b q γ) R f g ≤
        D * (diss (coupled γ b) f + tailCost f (wt (rawA d b γ)) (R/8) +
          broadRate d N R * normCost f (wt (rawA d b γ))) := by
  haveI : NeZero d := ⟨by have := a.dim; omega⟩
  obtain ⟨C,_,hC,N,hN⟩ := hA.weights d
  obtain ⟨K,_,hK,hk⟩ := hQ.close_real
  have hu := toll_fin a.dim (ENNReal.ofReal_ne_top (r:=2/c))
  refine ⟨2*K*(toll d (ENNReal.ofReal (2/c))+
    (ENNReal.ofReal (4*L^2)*C+8*(C*M+1))),by finiteness,N,?_⟩
  intro R hR H₀ f g B hf hB hb hs hp
  have hh := (hs.budget hc hc' a t hL hR hf.pos hp (hN ⊤ L R hL.1 hR)).bound a t hf.meas
    (burnt_meas hf.meas R hs.meas) (upfront_meas hA hf.meas _ _ _) (reinvest_meas hA hf.meas hB _ _ _)
  rw [upfront_int hA hf,reinvest_int hA hf.meas hB] at hh
  refine (hf.fund_lower hs.meas (by linarith [hL.2.1]) hQ hK hk).trans
    ((mul_le_mul_of_nonneg_left hh (zero_le _)).trans ?_)
  refine le_trans ?_ (bill_compare _ _ _ _ _ _ _ _ _
    (tail_mono (by linarith [hL.1] : R/8 ≤ R) f (wt (rawA d b γ))))
  gcongr

end P23081.V3

