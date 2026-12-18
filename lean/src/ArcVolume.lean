import ProductSuffices
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {t : ℝ} {I : Set ℝ}

theorem arcVolume (hd : 2 ≤ d) (u : Dir d) (hm : MeasurableSet I) (hi : I ⊆ front) :
    arcMeasure u I = area d * ∫⁻ θ in I, ENNReal.ofReal (sin θ^(d-2)) := by
  let f := I.indicator (fun _ => (1:ℝ≥0∞))
  have he := arc_integral hd u (f:=f) (measurable_const.indicator hm)
  have hu : (∫⁻ σ, f (arc (u,σ)) ∂surf d) = arcMeasure u I := by
    change (∫⁻ σ, (capSet u I).indicator (fun _ => (1:ℝ≥0∞)) σ ∂surf d) = _
    rw [lintegral_indicator (cap_meas u hm),setLIntegral_one,cap_mass u u hm]
  rw [hu] at he
  apply he.trans
  unfold area
  congr 1
  have hw := setLIntegral_indicator (μ:=(volume : Measure ℝ)) (t:=Ioo 0 π)
    hm (fun θ => ENNReal.ofReal (sin θ^(d-2)))
  rw [inter_eq_self_of_subset_left (hi.trans front_sub)] at hw
  refine Eq.trans ?_ hw
  apply lintegral_congr; intro θ
  by_cases h : θ ∈ I <;> simp [f,h]

lemma sector_sin (ht : 0 < t) (hi : I ⊆ sector t) (θ : ℝ) (hθ : θ ∈ I) :
    sin t ≤ sin θ := by
  exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (hi hθ).2 (hi hθ).1

lemma arcVolume_lower (hd : 2 ≤ d) (u : Dir d) (ht : 0 < t) (hm : MeasurableSet I)
    (hi : I ⊆ sector t) :
    area d * (ENNReal.ofReal (sin t^(d-2)) * volume I) ≤ arcMeasure u I := by
  have hI : I ⊆ front := fun θ hθ => ⟨ht.trans_le (hi hθ).1,(hi hθ).2⟩
  rw [arcVolume hd u hm hI,← setLIntegral_const]
  apply mul_le_mul_of_nonneg_left _ (zero_le _)
  apply setLIntegral_mono' hm
  intro θ hθ
  have hlt : t < π := (hi hθ).1.trans_lt (front_sub (hI hθ)).2
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (sin_pos_of_pos_of_lt_pi ht hlt).le
    (sector_sin ht hi θ hθ) _)

end P23081.V3

