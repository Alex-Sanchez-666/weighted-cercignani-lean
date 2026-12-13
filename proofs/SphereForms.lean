import ScatteringSphere
open MeasureTheory Real Set Filter Topology
open scoped ContDiff NNReal
namespace P23081
variable {g p : R3 → ℝ} {m L : ℝ}

theorem sphereDEq (K : Kernel) (hg : Measurable g) : sphereD K g = D K g := by
  rw [sphereD,kernelIntegral K (entropyPairMeas K hg) (entropyExchange K g) (entropyDiagonal K g)]
  apply integral_congr_ae
  filter_upwards with z
  simp only [reducedKernel,entropyPair,(postShift z).1,(postShift z).2]
  ring

theorem reducedFormEq (K : Kernel) (g : R3 → ℝ) :
    reducedKernel K (formPair K g) =ᵐ[base]
      fun z => (ENNReal.ofReal (weight K z)).toReal • (inc g z^2/4) := by
  filter_upwards [ae_angle] with z hz
  rw [ENNReal.toReal_ofReal (weight_nonneg K z),smul_eq_mul,weight,abs_of_nonneg (folded_pos K hz)]
  simp only [reducedKernel,formPair,(postShift z).1,(postShift z).2,inc]
  ring

theorem sphereQEq (K : Kernel) (hg : Measurable g) : sphereQ K g = quadraticForm K g := by
  rw [sphereQ,kernelIntegral K (formPairMeas K hg) (formExchange K g) (formDiagonal K g),
    quadraticForm,collisionMeasure,integral_withDensity_eq_integral_toReal_smul
      (weight_meas K).ennreal_ofReal (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  exact integral_congr_ae (reducedFormEq K g)

theorem sphereQInt (K : Kernel) {C : ℝ≥0} (hg : LipschitzWith C g) :
    Integrable (sphereKernel K (formPair K g)) sphereBase := by
  apply (kernelIntegrable K (formPairMeas K hg.continuous.measurable) (formExchange K g)
    (formDiagonal K g)).mpr
  have hi := (integrable_withDensity_iff_integrable_smul' (weight_meas K).ennreal_ofReal
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))).mp (formInt K hg)
  exact hi.congr (reducedFormEq K g).symm

theorem reducedEntropyEq (K : Kernel) (p : R3 → ℝ) :
    reducedKernel K (entropyPair K (fun x => M x*p x)) =ᵐ[base]
      fun z => (ENNReal.ofReal (weight K z)).toReal • integrand p z := by
  filter_upwards [ae_angle] with z hz
  have he : M (z.1.1+jump z) * M (z.1.2-jump z) = M z.1.1*M z.1.2 := balance _ _ _ _
  simp only [reducedKernel,entropyPair,(postShift z).1,(postShift z).2]
  rw [ENNReal.toReal_ofReal (weight_nonneg K z),smul_eq_mul,weight,
    abs_of_nonneg (folded_pos K hz),integrand]
  rw [mul_mul_mul_comm (M z.1.1) (p z.1.1),
    mul_mul_mul_comm (M (z.1.1+jump z)) (p (z.1.1+jump z)),he,
    diss_scale (mul_pos (Mpos _) (Mpos _)).ne']
  ring

theorem sphereDInt (K : Kernel) (h : RatioClass m L p) :
    Integrable (sphereKernel K (entropyPair K (fun x => M x*p x))) sphereBase := by
  have hm : Measurable M := by unfold M gaussian; fun_prop
  apply (kernelIntegrable K (entropyPairMeas K (hm.mul h.smooth.continuous.measurable))
    (entropyExchange K _) (entropyDiagonal K _)).mpr
  obtain ⟨C,hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport h.logCompact h.logSmooth (by simp)
  have hi := formInt K hC
  have hd := dissSandwich h.lower h.bounds
  have hj : Integrable (integrand p) (collisionMeasure K) := by
    apply (hi.const_mul (L^2)).mono'
    · have hu := h.smooth.continuous.measurable
      have ht := jump_meas
      unfold integrand diss
      fun_prop
    filter_upwards with z
    have hn : 0 ≤ integrand p z := le_trans (by positivity) (hd z).1
    rw [Real.norm_eq_abs,abs_of_nonneg hn]
    exact (hd z).2
  have hv := (integrable_withDensity_iff_integrable_smul' (weight_meas K).ennreal_ofReal
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))).mp hj
  exact hv.congr (reducedEntropyEq K p).symm
end P23081
