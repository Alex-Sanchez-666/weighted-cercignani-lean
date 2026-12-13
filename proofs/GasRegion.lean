import GasBudget
open MeasureTheory Real Set Filter
namespace P23081
noncomputable def hardFactor (z : Phase) := ‖z.1.1-z.1.2‖*(sin z.2.1/2)

theorem GasProfile.active {h : R3 → ℝ} (hp : GasProfile h) :
    ¬ ∀ᵐ z ∂base, 0 < hardFactor z → inc h z = 0 := by
  intro ha
  unfold base at ha
  have hb := Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae ha)
  obtain ⟨t,ht,hf,φ,hφ⟩ := activeAngle hardSection hb
  rw [hardFold] at hf
  have hs (x : R3) (hx : 2 < ‖x‖) : h x = 0 := by
    by_contra hn
    exact hx.not_ge (hp.support hn).2.le
  have hz : ∀ᵐ x ∂volume, h x = 0 := by
    filter_upwards [Measure.ae_ae_of_ae_prod hφ] with x hx
    obtain ⟨y,hy,he⟩ := largePartner hx (2+‖x‖+(2+‖x‖)/sin (t/2))
    obtain ⟨hxy,hy',hc,hd⟩ := escape x y ht φ (by norm_num : (0:ℝ)<2) hy
    have heq := he (mul_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)) hf)
    change h (x+shift (x-y) t φ)+h (y-shift (x-y) t φ)-h x-h y = 0 at heq
    rw [hs _ hc,hs _ hd,hs _ hy'] at heq
    linarith
  apply (one_ne_zero : (1:ℝ) ≠ 0)
  rw [← hp.plus]
  apply integral_eq_zero_of_ae
  filter_upwards [hz] with x hx
  simp [hx]

structure GasRegion (h : R3 → ℝ) (S : Set Phase) (R d : ℝ) : Prop where
  radius : 0 < R
  gap : 0 < d
  meas : MeasurableSet S
  finite : base S ≠ ⊤
  mass : 0 < base.real S
  bounds : ∀ z ∈ S, ‖z.1‖ ≤ R ∧ d ≤ hardFactor z ∧ d ≤ |inc h z|

theorem gasRegionExists {h : R3 → ℝ} (hp : GasProfile h) : ∃ S R d, GasRegion h S R d := by
  let r := fun n : ℕ => (n:ℝ)+1
  let S := fun n : ℕ => {z : Phase | ‖z.1‖ ≤ r n ∧ 1/r n ≤ hardFactor z ∧ 1/r n ≤ |inc h z|}
  have hex : ∃ n, base (S n) ≠ 0 := by
    by_contra! hn
    have ha : ∀ᵐ z ∂base, ∀ n, z ∉ S n := by
      apply ae_all_iff.mpr
      intro n
      rw [ae_iff]
      simpa using hn n
    apply hp.active
    filter_upwards [ha] with z hz
    intro hq
    by_contra hc
    obtain ⟨n,hn'⟩ := exists_nat_gt (max ‖z.1‖ (max (1/hardFactor z) (1/|inc h z|)))
    have hu : max ‖z.1‖ (max (1/hardFactor z) (1/|inc h z|)) ≤ r n := by unfold r; linarith
    obtain ⟨h1,h2⟩ := max_le_iff.mp hu
    obtain ⟨h3,h4⟩ := max_le_iff.mp h2
    have hr : 0 < r n := by unfold r; positivity
    apply hz n
    exact ⟨h1,(div_le_iff₀ hr).mpr (by rw [mul_comm]; exact (div_le_iff₀ hq).mp h3),
      (div_le_iff₀ hr).mpr (by rw [mul_comm]; exact (div_le_iff₀ (abs_pos.mpr hc)).mp h4)⟩
  obtain ⟨n,hn⟩ := hex
  have hsub : S n ⊆ Metric.closedBall (0 : R3 × R3) (r n) ×ˢ (univ : Set (ℝ × ℝ)) := by
    intro z hz
    exact ⟨by rw [Metric.mem_closedBall,dist_zero_right]; exact hz.1,mem_univ _⟩
  have hfin : base (S n) < ⊤ := by
    refine lt_of_le_of_lt (measure_mono hsub) ?_
    rw [base,Measure.prod_prod]
    exact ENNReal.mul_lt_top measure_closedBall_lt_top (measure_lt_top _ _)
  have hr : 0 < r n := by unfold r; positivity
  refine ⟨S n,r n,1/r n,hr,by positivity,?_,hfin.ne,ENNReal.toReal_pos hn hfin.ne,fun _ hz => hz⟩
  have hm := hp.smooth.continuous.measurable
  have hi : Measurable (inc h) := by
    have hj := jump_meas
    unfold inc
    fun_prop
  have hk : Measurable hardFactor := by unfold hardFactor; fun_prop
  exact (measurableSet_le measurable_fst.norm measurable_const).inter
    ((measurableSet_le measurable_const hk).inter (measurableSet_le measurable_const hi.abs))
end P23081
