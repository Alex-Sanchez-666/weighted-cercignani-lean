import RadialSplit
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

theorem halfPolar {F : ℝ × ℝ → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ x, ∫⁻ y in Ioi (0:ℝ), F (x,y)) =
      ∫⁻ r in Ioi (0:ℝ), ∫⁻ θ in Ioo 0 π,
         ENNReal.ofReal r * F (r * cos θ, r * sin θ) := by
  let G := fun p : ℝ × ℝ => (Ioi (0:ℝ)).indicator (fun y => F (p.1,y)) p.2
  have hm : Measurable G := by
    change Measurable (fun p : ℝ × ℝ => if p.2 ∈ Ioi (0:ℝ) then F (p.1,p.2) else 0)
    exact Measurable.ite (measurable_snd measurableSet_Ioi) hF measurable_const
  have he : (∫⁻ p, G p) = ∫⁻ x, ∫⁻ y in Ioi (0:ℝ), F (x,y) := by
    rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,lintegral_prod G hm.aemeasurable]
    exact lintegral_congr fun x => lintegral_indicator measurableSet_Ioi _
  rw [← he,← lintegral_comp_polarCoord_symm,polarCoord_target]
  simp only [polarCoord_symm_apply, smul_eq_mul]
  rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
    setLIntegral_prod _ (by apply Measurable.aemeasurable; fun_prop)]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro r hr
  change 0 < r at hr
  let g := fun θ => ENNReal.ofReal r * F (r * cos θ, r * sin θ)
  have hs : Ioo 0 π ∩ Ioo (-π) π = Ioo 0 π := inter_eq_self_of_subset_left
    (Ioo_subset_Ioo (by linarith [pi_pos]) le_rfl)
  have hh := setLIntegral_indicator (μ:=(volume : Measure ℝ)) (t:=Ioo (-π) π)
    (s:=Ioo 0 π) measurableSet_Ioo g
  rw [hs] at hh
  refine Eq.trans ?_ hh
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro θ hθ
  dsimp only [G,g]
  by_cases ht : 0 < θ
  · rw [indicator_of_mem (show r * sin θ ∈ Ioi (0:ℝ) from
        mul_pos hr (sin_pos_of_pos_of_lt_pi ht hθ.2)),indicator_of_mem (show θ ∈ Ioo 0 π from ⟨ht,hθ.2⟩)]
  · have hy := mul_nonpos_of_nonneg_of_nonpos hr.le
      (sin_nonpos_of_nonpos_of_neg_pi_le (le_of_not_gt ht) hθ.1.le)
    rw [indicator_of_notMem (show r * sin θ ∉ Ioi (0:ℝ) from not_lt.mpr hy),
      indicator_of_notMem (show θ ∉ Ioo 0 π from fun h => ht h.1),mul_zero]

end P23081.V3

