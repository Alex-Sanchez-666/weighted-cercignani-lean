import TangentDebit
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {B : Kernel} {f : Vel d → ℝ}

lemma jump_supported {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    jump x y = ENNReal.ofReal (supporting x y x y) := by
  rw [supporting_self hx hy,jump]
  split
  · next he => simp [he]
  · rw [if_neg (not_or.mpr ⟨hx.ne',hy.ne'⟩)]

lemma charge_split (hp : ∀ v, 0 < f v) (z : Event d) :
    changeLog f z ≤ incLoss f (tensor2 f f) z + incLoss f (tensor2 f f) z.swap := by
  have h (p : Phase d) : 0 < tensor2 f f p := mul_pos (hp _) (hp _)
  change jump (tensor2 f f z.1) (tensor2 f f z.2) ≤ _
  rw [jump_supported (h _) (h _)]
  simp only [incLoss,Prod.snd_swap,Prod.fst_swap]
  rcases le_total (tensor2 f f z.2) (tensor2 f f z.1) with he|he
  · rw [if_pos he]; exact le_self_add
  rw [if_pos he,supporting_reversal]
  exact le_add_self

theorem diss_debit [NeZero d] (hb : Measurable (uncurry B))
    (hf : Measurable f) (hp : ∀ v, 0 < f v) :
    diss B f ≤ debit B f (tensor2 f f) := by
  have hh := incLoss_meas hf (tensor_meas hf hf)
  rw [diss_eq]
  refine le_trans (mul_le_mul_of_nonneg_left (collision_order B (charge_split hp)) (zero_le _)) ?_
  have hu : Measurable (fun z : Event d => incLoss f (tensor2 f f) z.swap) :=
    hh.comp measurable_swap
  rw [collision_sum hb hh hu,collision_reversal hb hh,← two_mul,
    ← mul_assoc]
  apply mul_le_of_le_one_left'
  rw [ENNReal.inv_mul_le_iff (by norm_num) (by norm_num),mul_one]
  norm_num

end P23081.V3

