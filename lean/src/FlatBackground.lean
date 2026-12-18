import PowerSupply
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {g : Vel d → ℝ} {e K J A τ a t R : ℝ} {n : ℕ}

lemma OrdinarySupply.bg_flat (h : OrdinarySupply g e n K J A) (hτ : 0 < τ) :
    ∃ L : ℝ, 0 < L ∧ FlatLoss g L ∧
      ∀ {R a t : ℝ}, Balanced d e R τ a t → FlatLoss (background g τ a t) L := by
  have ha := h.apos
  have hl : 0 < log 2 := log_pos (by norm_num)
  let M := |log ((A+1)/τ)| / log 2
  have hm : 0 ≤ M := by unfold M; positivity
  refine ⟨J+M,add_pos_of_pos_of_nonneg h.jpos hm,h.flat.weaken (le_add_of_nonneg_right hm),?_⟩
  intro R a t b x y z hz ht
  have h₁ := mul_pos hτ (h.pop.strict x)
  have h₂ := mul_pos hτ (h.pop.strict y)
  have hx := h.bg_range b x
  have hy := h.bg_range b y
  apply le_trans (Real.log_le_log (div_pos (h₁.trans_le hx.1) (h₂.trans_le hy.1))
    (div_le_div₀ (h₁.le.trans (hx.1.trans hx.2)) hx.2 h₂ hy.1))
  rw [mul_div_mul_comm,log_mul (by positivity)
    (div_pos (h.pop.strict _) (h.pop.strict _)).ne',add_mul,add_comm (J * _)]
  apply add_le_add _ (h.flat x y z hz ht)
  calc
    _ ≤ |log ((A+1)/τ)| := le_abs_self _
    _ = M * log 2 := (div_mul_cancel₀ _ hl.ne').symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) (by nlinarith)) hm

lemma OrdinarySupply.bg_data (h : OrdinarySupply g e n K J A) (hτ : 0 < τ)
    (b : Balanced d e R τ a t) :
    PacketData (background g τ a t) 0 n (K+K) :=
  ((h.cold t b.low b.high).scaled b.cold_pos b.cold_le).blend
    (h.data.scaled hτ b.tail_le)

end P23081.V3

