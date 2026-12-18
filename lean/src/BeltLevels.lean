import BeltCancellation
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

theorem belt_levels (hd : 2 ≤ d) (H₀ Γ : ℝ) :
    ∃ K : ℝ, 2 ≤ K ∧ ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∀ {γ ν : ℝ} {f : Density d} {D}, BeltData H₀ Γ γ ν f D →
      ∀ t, SmallAngle t → levelCost γ f (K / t^(2*densityDim d)) ≤
        C * (ENNReal.ofReal (t^ν) * D) := by
  haveI : NeZero d := ⟨by omega⟩
  obtain ⟨u⟩ := exists_dir hd
  obtain ⟨a,r,ha,hr,c,hc,hcf,hp⟩ := positive_partners (d:=d) H₀
  have hF : 0 < clearFactor d c := by
    have := beltArea_pos hd
    exact ENNReal.half_pos (by positivity)
  have hf' : clearFactor d c ≠ ⊤ := by
    have := beltArea_fin d
    unfold clearFactor; finiteness
  have he : 2 * beltExcess d ≠ ⊤ := by unfold beltExcess; finiteness
  obtain ⟨L,hL,hB⟩ := largeLevel he hF
  let K := max 2 (4*L^2/a)
  let E := levelFee d c Γ a r
  have ht₀ := zero_lt_one.trans_le (thermalFactor_one hd hr)
  have he₀ : E ≠ 0 := by unfold E levelFee spikeRate; positivity
  have hef : E ≠ ⊤ := by unfold E levelFee spikeRate; finiteness
  refine ⟨K,le_max_left _ _,E⁻¹,by finiteness,?_⟩
  intro γ ν f D hf t ht
  have hγ : |γ| ≤ Γ := by rw [abs_of_nonneg hf.range.1]; exact hf.range.2
  have hu : levelCost γ f (K / t^(2*densityDim d)) =
      E⁻¹ * (E * levelCost γ f (K / t^(2*densityDim d))) := by
    rw [← mul_assoc,ENNReal.inv_mul_cancel he₀ hef,one_mul]
  rw [hu]
  apply mul_le_mul_of_nonneg_left _ (zero_le _)
  unfold E
  rw [level_fee_eq d ν Γ a r ht]
  apply mul_le_mul_of_nonneg_left _ (zero_le _)
  refine le_trans ?_ (hf.bound _ (constant_scale ht))
  rw [← mul_assoc,levelCost,← lintegral_const_mul' _ _
    (by unfold spikeRate; finiteness)]
  apply lintegral_mono; intro v
  dsimp only
  rw [mul_assoc (_ * _)]
  apply portion_charge (clear_meas hf.gas.meas measurableSet_Ioo)
    (belt_clear hf.gas u hr ht hcf hL hB (hp hf.gas v))
  exact fun _ _ h' => (belt_lower d ν γ ht).level hγ (belt_floor_pos d ν ht) ha hr hf.gas
    (level_test ha ht (le_max_right _ _)) h'

end P23081.V3

