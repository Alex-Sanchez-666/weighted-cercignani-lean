import SpherePoint
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {f : R3 → ℝ}

lemma sphere_factor (K : P23081.Kernel) {G : SpherePhase → ℝ}
    (hg : Measurable G) (hi : Integrable G sphereBase)
    (ρ : R3 → R3 → R3 → ℝ≥0∞) (hρ : ∀ v w, Measurable (ρ v w))
    (he : ∀ v w σ, ρ v w (-σ) = ρ v w σ)
    (hpoint : ∀ v w σ, angle (v-w) σ ∈ Ioo 0 π →
      0 ≤ G ((v,w),σ) ∧ ENNReal.ofReal (G ((v,w),σ)) =
        (4:ℝ≥0∞)⁻¹ * (ENNReal.ofReal (‖v-w‖^K.γ * K.b (angle (v-w) σ)) * ρ v w σ)) :
    ENNReal.ofReal (∫ z, G z ∂sphereBase) =
    (4:ℝ≥0∞)⁻¹ * ∫⁻ v, ∫⁻ w, ∫⁻ σ,
      ENNReal.ofReal (product K.γ (foldDensity K.b) ‖v-w‖ (angle (v-w) σ.val)) *
      ρ v w σ.val ∂surf 3 := by
  have hd : ∀ᵐ p : R3 × R3 ∂volume.prod volume, p.1 - p.2 ≠ 0 := by
    refine (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun
      (measurable_fst.sub measurable_snd) measurable_const).compl).mpr ?_
    filter_upwards with v
    have hne : ∀ᵐ w : R3, w ≠ v := by simp [ae_iff]
    exact hne.mono fun w hw => sub_ne_zero.mpr hw.symm
  have hn : ∀ᵐ z ∂sphereBase, 0 ≤ G z := by
    refine (Measure.ae_prod_iff_ae_ae (measurableSet_le measurable_const hg)).mpr ?_
    filter_upwards [hd] with p hv
    filter_upwards [almost_interior hv] with σ hs
    exact (hpoint _ _ σ hs.1).1
  rw [ofReal_integral_eq_lintegral_ofReal hi hn,
    sphereBase,lintegral_prod _ hg.ennreal_ofReal.aemeasurable]
  have hl : Measurable (fun p : R3 × R3 =>
      ∫⁻ σ, ENNReal.ofReal (G (p,σ)) ∂surface) := hg.ennreal_ofReal.lintegral_prod_right'
  rw [lintegral_prod _ hl.aemeasurable,← lintegral_const_mul' _ _ (by finiteness)]
  apply lintegral_congr
  intro v
  rw [← lintegral_const_mul' _ _ (by finiteness)]
  apply lintegral_congr_ae
  have hne : ∀ᵐ w : R3, w ≠ v := by simp [ae_iff]
  filter_upwards [hne] with w hw
  rw [← fold_angular K.meas K.pos K.γ (sub_ne_zero.mpr hw.symm) (hρ v w) (he v w),
    ← lintegral_const_mul' _ _ (by finiteness)]
  apply lintegral_congr_ae
  filter_upwards [almost_interior (sub_ne_zero.mpr hw.symm)] with σ hs
  exact (hpoint v w σ hs.1).2

theorem sphere_agrees (K : P23081.Kernel) (hm : Measurable f) (hp : ∀ x, 0 < f x)
    (hi : Integrable (sphereKernel K (entropyPair K f)) sphereBase) :
    ENNReal.ofReal (sphereD K f) = diss (product K.γ (foldDensity K.b)) f := by
  exact sphere_factor K (sphereKernelMeas K (entropyPairMeas K hm)) hi
    (eventJump f) (event_jump_meas hm) (event_jump_even f) (sphere_point K hp)

theorem sphere_smooth (K : P23081.Kernel) {p : R3 → ℝ} {m L : ℝ} (h : RatioClass m L p) :
    ENNReal.ofReal (sphereD K (fun x => M x * p x)) =
      diss (product K.γ (foldDensity K.b)) (fun x => M x * p x) := by
  have hm : Measurable M := by unfold M gaussian; fun_prop
  exact sphere_agrees K (hm.mul h.smooth.continuous.measurable)
    (fun x => mul_pos (by rw [← maxwell_three]; exact maxwell_pos _)
      (h.lower.trans_le (h.bounds x).1)) (sphereDInt K h)

end P23081.V3

