import OutputVolume
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

def clearZone (f : Vel d → ℝ) (v : Vel d) (a r : ℝ) (I : Set ℝ) (L : ℝ) :=
  visible f v a r I \ ((visible f v a r I ∩ excessOut f v (fun σ => σ.val) L) ∪
    (visible f v a r I ∩ excessOut f v (fun σ => -σ.val) L))

variable {f : Vel d → ℝ} {v : Vel d} {a r H₀ t L : ℝ} {I : Set ℝ}

lemma clear_meas (hf : Measurable f) (hI : MeasurableSet I) :
    MeasurableSet (clearZone f v a r I L) :=
  (visible_meas hf v hI).diff
    (((visible_meas hf v hI).inter (excess_meas hf v measurable_subtype_coe)).union
      ((visible_meas hf v hI).inter (excess_meas hf v measurable_subtype_coe.neg)))

lemma clear_outputs {w : Vel d} {σ : Dir d} (h : (w,σ) ∈ clearZone f v a r I L) :
    f (out v w σ.val) ≤ L ∧ f (out v w (-σ.val)) ≤ L :=
  ⟨not_lt.mp (fun h' => h.2 (Or.inl ⟨h.1,h'⟩)),
    not_lt.mp (fun h' => h.2 (Or.inr ⟨h.1,h'⟩))⟩

lemma Gas.clear_mass (hf : Gas H₀ f) (u : Dir d) (hr : 0 < r)
    (ht : 0 < t) (ht' : t ≤ π/2) (hI : MeasurableSet I) (hi : I ⊆ sector t)
    {c : ℝ≥0∞} (hc : c ≠ ⊤) (hm : c ≤ volume (partner f v a r)) (hL : 0 < L)
    (hB : 2 * excessCost d t * (ENNReal.ofReal L)⁻¹ ≤ arcMeasure u I * c / 2) :
    arcMeasure u I * c / 2 ≤ mixed d (clearZone f v a r I L) := by
  have h₁ := hf.bad_output (a:=a) v hr ht ht' hI hi measurable_subtype_coe unit_dir
    (fun _ => Or.inl rfl) hL
  have h₂ := hf.bad_output (a:=a) v hr ht ht' hI hi measurable_subtype_coe.neg
    (fun _ => by simp) (fun _ => Or.inr rfl) hL
  apply le_trans _ le_measure_diff
  rw [visible_measure u hf.meas hr hI]
  have h₃ := (measure_union_le _ _).trans (add_le_add h₁ h₂)
  rw [← two_mul,← mul_assoc] at h₃
  apply le_trans _ (tsub_le_tsub (mul_le_mul_of_nonneg_left hm (zero_le _)) (h₃.trans hB))
  exact (ENNReal.sub_half (by finiteness : arcMeasure u I * c ≠ ⊤)).ge

end P23081.V3

