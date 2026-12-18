import OrbitBound
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

abbrev Radius := ↥(Ioi (0:ℝ))
abbrev rays (d : ℕ) := Measure.volumeIoiPow (d-1)

theorem radial_split [NeZero d] {f : Vel d → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, f x) = ∫⁻ r, ∫⁻ k, f (r.val • k.val) ∂surf d ∂rays d := by
  let e := (homeomorphUnitSphereProd (Vel d)).toMeasurableEquiv
  have hp := (volume : Measure (Vel d)).measurePreserving_homeomorphUnitSphereProd.symm e
  rw [show Module.finrank ℝ (Vel d) = d by simp [Vel]] at hp
  have he : (∫⁻ x, f x) = ∫⁻ x : (↑({0}ᶜ : Set (Vel d))), f x.val
      ∂(volume.comap (Subtype.val)) := by
    rw [lintegral_subtype_comap (measurableSet_singleton _).compl f, restrict_compl_singleton]
  rw [he, ← hp.lintegral_comp (f:=fun x => f x.val) (hf.comp measurable_subtype_coe),
    lintegral_prod_symm _ (by exact ((hf.comp measurable_subtype_coe).comp hp.measurable).aemeasurable)]
  rfl

theorem rays_int (d : ℕ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ r, f r.val ∂rays d) =
      ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (r^(d-1)) * f r := by
  unfold rays Measure.volumeIoiPow
  rw [lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (show Measurable (fun r : Radius => f r.val) from hf.comp measurable_subtype_coe)]
  exact lintegral_subtype_comap measurableSet_Ioi (fun x => ENNReal.ofReal (x^(d-1)) * f x)

theorem radial_lintegral [NeZero d] {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x : Vel d, f ‖x‖) =
      surf d univ * ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (r^(d-1)) * f r := by
  rw [radial_split (d:=d) (f:=fun x => f ‖x‖) (hf.comp measurable_norm),← rays_int _ hf,
    ← lintegral_const_mul _ (show Measurable (fun r : Radius => f r.val) from hf.comp measurable_subtype_coe)]
  apply lintegral_congr; intro r
  have hn (k : Dir d) : ‖r.val • k.val‖ = r.val := by
    rw [norm_smul,unit_dir,mul_one,Real.norm_eq_abs,abs_of_pos r.property]
  simp only [hn,lintegral_const,mul_comm]

theorem surf_mass [NeZero d] : surf d univ ≠ 0 :=
  mt Measure.measure_univ_eq_zero.mp (Measure.toSphere_ne_zero _)

theorem surf_finite (d : ℕ) : surf d univ ≠ ⊤ := measure_ne_top _ _

end P23081.V3

