import BeltFamily
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {ν δ t γ Γ L r H₀ : ℝ} {S : ℝ → ℝ} {f : Density d} {F : Phase d → ℝ}

lemma belt_at_arc (d : ℕ) (ν γ : ℝ) (hr : 0 < r) (ht : SmallAngle t)
    {θ : ℝ} (ha : 0 ≤ θ) :
    rate (product γ (belt d ν t)) r θ =
      ENNReal.ofReal (r^γ) * foldB (belt d ν t) θ := by
  rcases ha.eq_or_lt with h|h
  · subst θ
    simp [rate,product,foldB,front,belt_zero d ν ht]
  by_cases hl : θ ≤ π/2
  · rw [rate,product,if_pos hl,ENNReal.ofReal_mul (by positivity),foldB,
      indicator_of_mem (show θ ∈ front from ⟨h,hl⟩)]
  simp [rate,product,foldB,front,hl]

lemma belt_form_eq (ν γ : ℝ) (hr : 0 < r) (ht : SmallAngle t)
    {Z : Dir d → ℝ} (hz : Measurable Z) :
    form (rate (product γ (belt d ν t)) r) Z =
      ENNReal.ofReal (r^γ) * form (foldB (belt d ν t)) Z := by
  have hm := foldB_meas (belt_meas d ν t)
  rw [form,form,← lintegral_const_mul _ (edge_meas hm hz)]
  apply lintegral_congr
  intro k
  dsimp only [edge]
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro σ
  rw [belt_at_arc d ν γ hr ht (arc_range k σ).1,mul_assoc]

end P23081.V3

