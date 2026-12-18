import VisiblePartners
import KickInverse
import VolumeInverse
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

open scoped NNReal
variable {f : Vel d → ℝ} {a r H₀ t L : ℝ} {I : Set ℝ}

def excessOut (f : Vel d → ℝ) (v : Vel d) (s : Dir d → Vel d) (L : ℝ) :=
  {p : BathPair d | L < f (out v p.1 (s p.2))}

lemma excess_meas (hf : Measurable f) (v : Vel d) {s : Dir d → Vel d} (hs : Measurable s) :
    MeasurableSet (excessOut f v s L) := by
  apply measurableSet_lt measurable_const
  apply hf.comp
  unfold out; fun_prop

lemma Gas.excess (hf : Gas H₀ f) (hL : 0 < L) :
    volume {x | L < f x} ≤ (ENNReal.ofReal L)⁻¹ := by
  rw [← one_div,ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hL).ne')
    (Or.inl ENNReal.ofReal_ne_top),mul_comm,← hf.massE]
  exact le_trans (mul_le_mul_of_nonneg_left (measure_mono
    (show {x | L < f x} ⊆ {x | ENNReal.ofReal L ≤ dens f x} from
      fun _ h => ENNReal.ofReal_le_ofReal (le_of_lt h))) (zero_le _))
    (mul_meas_ge_le_lintegral (dens_meas hf.meas) _)

def inverseConst (t : ℝ) : ℝ≥0 := ( (1+(1-cos t)⁻¹)*2 ).toNNReal
def excessCost (d : ℕ) (t : ℝ) :=
  ((inverseConst t : ℝ≥0∞)^d * surf d univ)

lemma Gas.bad_output (hf : Gas H₀ f) (v : Vel d) (hr : 0 < r)
    (ht : 0 < t) (ht' : t ≤ π/2) (hI : MeasurableSet I) (hi : I ⊆ sector t)
    {s : Dir d → Vel d} (hs : Measurable s) (hn : ∀ σ, ‖s σ‖ = 1)
    (hp : ∀ σ, s σ = σ.val ∨ s σ = -σ.val) (hL : 0 < L) :
    mixed d (visible f v a r I ∩ excessOut f v s L) ≤
      excessCost d t * (ENNReal.ofReal L)⁻¹ := by
  rw [Measure.prod_apply_symm ((visible_meas hf.meas v hI).inter (excess_meas hf.meas v hs)),
      excessCost,mul_right_comm,← lintegral_const]
  apply lintegral_mono; intro σ
  let S := (fun w => (w,σ)) ⁻¹' (visible f v a r I ∩ excessOut f v s L)
  have hd := sector_pos ht ht'
  have H (w : Vel d) (h : w ∈ S) : 0 < ‖v-w‖ ∧ ⟪v-w,s σ⟫ ≤ cos t * ‖v-w‖ := by
    have hw : 0 < ‖v-w‖ := hr.trans_le h.1.1.2.2
    have hh := sector_dot hw ht σ (hi h.1.2)
    refine ⟨hw,?_⟩
    rcases hp σ with e|e
    · rw [e]; exact hh.2
    rw [e,inner_neg_right]
    exact (neg_nonpos.mpr hh.1).trans (mul_nonneg hd.1 hw.le)
  apply le_trans _ (mul_le_mul_of_nonneg_left (hf.excess hL) (zero_le _))
  apply volume_preimage_bound (f:=fun w => out v w (s σ)) (S:=S)
  · intro w hw z hz
    have he : 0 < 1-cos t := sub_pos.mpr hd.2
    rw [inverseConst, Real.coe_toNNReal _ (by positivity)]
    exact output_inverse hd.2 (hn σ) (H w hw).1 (H z hz).1 (H w hw).2 (H z hz).2
  · exact fun _ hw => hw.2

end P23081.V3

