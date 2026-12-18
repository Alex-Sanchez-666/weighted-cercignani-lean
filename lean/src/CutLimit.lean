import CutLinear
open MeasureTheory Real Set Filter Topology
open scoped ContDiff NNReal
namespace P23081

noncomputable def formDensity (K : Kernel) (g : R3 → ℝ) (z : Phase) :=
  weight K z*(inc g z^2/4)

theorem formDensityInt (K : Kernel) {g : R3 → ℝ} {C : ℝ≥0} (hl : LipschitzWith C g) :
    Integrable (formDensity K g) base := by
  have hi := (integrable_withDensity_iff_integrable_smul' (weight_meas K).ennreal_ofReal
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))).mp (formInt K hl)
  refine hi.congr (Eventually.of_forall fun z => ?_)
  simp only [ENNReal.toReal_ofReal (weight_nonneg K z),smul_eq_mul,formDensity]

theorem formDensityIntegral (K : Kernel) (g : R3 → ℝ) :
    (∫ z, formDensity K g z ∂base) = quadraticForm K g := by
  rw [quadraticForm,collisionMeasure,integral_withDensity_eq_integral_toReal_smul
    (weight_meas K).ennreal_ofReal (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  filter_upwards with z
  rw [ENNReal.toReal_ofReal (weight_nonneg K z),smul_eq_mul]
  rfl

theorem cutIndicator (K : Kernel) (g : R3 → ℝ) (d : ℝ) :
    cutForm K d g = ∫ z, {z : Phase | d ≤ z.2.1}.indicator (formDensity K g) z ∂base := by
  apply integral_congr_ae
  filter_upwards with z
  simp only [cutWeight,indicator,mem_setOf_eq,formDensity]
  split <;> simp

theorem cutMeas (d : ℝ) : MeasurableSet {z : Phase | d ≤ z.2.1} :=
  measurableSet_le measurable_const (measurable_fst.comp measurable_snd)

theorem cutAntitone (K : Kernel) {g : R3 → ℝ} {C : ℝ≥0} (hl : LipschitzWith C g) :
    Antitone (fun d => cutForm K d g) := by
  intro a b hab
  have hi := formDensityInt K hl
  simp only [cutIndicator]
  apply integral_mono (hi.indicator (cutMeas b)) (hi.indicator (cutMeas a))
  intro z
  have hn : 0 ≤ formDensity K g z :=
    mul_nonneg (weight_nonneg K z) (div_nonneg (sq_nonneg _) (by norm_num))
  by_cases hb : b ≤ z.2.1
  · simp [hb,hab.trans hb]
  simp only [indicator_of_notMem (show z ∉ {z : Phase | b ≤ z.2.1} from hb)]
  exact indicator_nonneg (fun y _ => mul_nonneg (weight_nonneg K y)
    (div_nonneg (sq_nonneg _) (by norm_num))) z

theorem cutLimit (K : Kernel) {g : R3 → ℝ} {C : ℝ≥0} (hl : LipschitzWith C g) :
    Tendsto (fun d => cutForm K d g) (𝓝[>] 0) (𝓝 (quadraticForm K g)) := by
  have hi := formDensityInt K hl
  simp_rw [cutIndicator,← formDensityIntegral]
  refine tendsto_integral_filter_of_dominated_convergence (fun z => ‖formDensity K g z‖)
    (Eventually.of_forall fun d => (hi.indicator (cutMeas d)).aestronglyMeasurable)
    (Eventually.of_forall fun d => Eventually.of_forall fun z => ?_) hi.norm ?_
  · simp only [indicator]
    split <;> simp
  filter_upwards [ae_angle] with z hz
  apply tendsto_const_nhds.congr'
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hz.1)] with d hd
  exact (indicator_of_mem (show z ∈ {z : Phase | d ≤ z.2.1} from le_of_lt hd) _).symm

theorem linearPairingLimit (K : Kernel) {g : R3 → ℝ} (hs : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g) :
    Tendsto (fun d => linearPairing K d g) (𝓝[>] 0) (𝓝 (sphereQ K g)) := by
  obtain ⟨C,hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hs (by simp)
  rw [sphereQEq K hs.continuous.measurable]
  refine (cutLimit K hC).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with d hd
  exact (cutIdentity K hd hs.continuous hc).symm
end P23081
