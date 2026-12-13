import AnalyticSpan
open MeasureTheory Set Real Filter Topology
open scoped ContDiff
namespace P23081

noncomputable def raw (q : ℝ) (p : R3 → ℝ) := ∫ x, M x * speed x^q * (p x*log (p x))
def ControlsRaw (K : Kernel) (m L q : ℝ) (A : Set (R3 → ℝ)) :=
  ∃ c : ℝ, 0 < c ∧ ∀ p, RatioClass m L p → Physical p → Matches A p →
    c*raw q p ≤ D K (fun x => M x*p x)

theorem splitRaw {m L : ℝ} {p : R3 → ℝ} (hp : RatioClass m L p) (q : ℝ) :
    raw q p = (∫ x, M x*(p x-1)*speed x^q) + E q p := by
  have hm : Continuous M := by unfold M gaussian; fun_prop
  have hw : Continuous (fun x => speed x ^ q) :=
    (show Continuous speed by unfold speed; fun_prop).rpow_const (fun x => Or.inl (speed_pos x).ne')
  have ht := hp.smooth.continuous
  have hl := ht.log (fun x => (hp.lower.trans_le (hp.bounds x).1).ne')
  have hz (x) (hx : x ∉ tsupport (fun x => p x-1)) : p x = 1 :=
    sub_eq_zero.mp (not_ne_iff.mp (fun hn => hx (subset_tsupport _ hn)))
  have hi : Integrable (fun x => M x * (p x-1)*speed x^q) :=
    ((hm.mul (ht.sub continuous_const)).mul hw).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hp.compact (fun x hx => by simp [hz x hx]))
  have hj : Integrable (fun x => M x*speed x^q*Phi (p x)) :=
    ((hm.mul hw).mul (((ht.mul hl).sub ht).add continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hp.compact (fun x hx => by simp [hz x hx]))
  unfold raw E
  rw [← integral_add hi hj]
  apply integral_congr_ae
  filter_upwards with x
  unfold Phi
  ring

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {A : ℝ → V}
theorem represented_eq {q m L : ℝ} (h : represented A (powerW q))
    {p : R3 → ℝ} (hp : RatioClass m L p) (ha : Matches (profiles A) p) :
    raw q p = E q p := by
  obtain ⟨f,hf⟩ := h
  have hw : (fun x => speed x^q) ∈ profiles A :=
    ⟨f,fun x hx => (hf _ (norm_pos_iff.mpr hx)).symm⟩
  rw [splitRaw hp,ha _ hw,zero_add]

theorem radialMoment {g : ℝ → ℝ} (hs : Function.support g ⊆ Ioo (1:ℝ) 2)
    (f : R3 → ℝ) (w : ℝ → ℝ) (he : ∀ x, x ≠ 0 → f x = w ‖x‖) :
    (∫ x, M x * g ‖x‖ * f x) = ∫ r, g r*w r ∂μR := by
  have hz (r : ℝ) (hr : r ≤ 0) : g r = 0 := by
    by_contra h
    linarith [(hs h).1]
  rw [← radiusIntegral (fun r => g r*w r) (by intro r hr; simp [hz r hr])]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x = 0
  · simp [hx,hz 0 le_rfl]
  rw [he x hx,smul_eq_mul,mul_assoc]

theorem radialPhysical {g : ℝ → ℝ} (hs : Function.support g ⊆ Ioo (1:ℝ) 2)
    (hg : Continuous g) (h₀ : (∫ r, g r * 1 ∂μR) = 0)
    (h₂ : (∫ r, g r * r^2 ∂μR) = 0) :
    Homogeneous (range mode) (fun x => g ‖x‖) := by
  rintro _ ⟨a,rfl⟩
  have hz : HasCompactSupport (fun x : R3 => M x * g ‖x‖) := by
    apply HasCompactSupport.intro (isCompact_closedBall (0:R3) 2)
    intro x hx
    have hn : g ‖x‖ = 0 := by
      by_contra h
      exact hx (by rw [Metric.mem_closedBall,dist_zero_right]; exact (hs h).2.le)
    simp [hn]
  let j := fun x : R3 => M x * g ‖x‖
  have hj : Continuous j := (show Continuous M by unfold M gaussian; fun_prop).mul (hg.comp continuous_norm)
  have hi : Integrable (fun x => j x * mode a x) :=
    (hj.mul (modeCont a)).integrable_of_hasCompactSupport hz.mul_right
  have hneg := integral_neg_eq_self (fun x => j x * mode a x) volume
  have hn : Integrable (fun x => j (-x) * mode a (-x)) := by
    apply ((hj.comp continuous_neg).mul ((modeCont a).comp continuous_neg)).integrable_of_hasCompactSupport
    apply HasCompactSupport.intro (isCompact_closedBall (0:R3) 2)
    intro x hx
    have he : g ‖-x‖ = 0 := by
      by_contra h
      exact hx (by rw [Metric.mem_closedBall,dist_zero_right,← norm_neg]; exact (hs h).2.le)
    simp only [Function.comp_apply,j,he,mul_zero,zero_mul]
  have hmoment : (∫ x, j x * mode a x) + (∫ x, j (-x)*mode a (-x)) =
      2*a.1*(∫ x, j x*1)+2*a.2.2*(∫ x, j x*‖x‖^2) := by
    have ha : Integrable (fun x => j x*1) :=
      (hj.mul continuous_const).integrable_of_hasCompactSupport hz.mul_right
    have hb : Integrable (fun x => j x*‖x‖^2) :=
      (hj.mul (continuous_norm.pow 2)).integrable_of_hasCompactSupport hz.mul_right
    rw [← integral_add hi hn,← integral_const_mul,← integral_const_mul,
      ← integral_add (ha.const_mul _) (hb.const_mul _)]
    apply integral_congr_ae
    filter_upwards with x
    simp only [j,mode,M,norm_neg,inner_neg_right]
    ring
  have hu : (∫ x, j x*1) = 0 := (radialMoment hs _ (fun _ => 1) (fun _ _ => rfl)).trans h₀
  have hv : (∫ x, j x*‖x‖^2) = 0 := (radialMoment hs _ (fun r => r^2) (fun _ _ => rfl)).trans h₂
  rw [hu,hv,hneg] at hmoment
  change (∫ x, j x*mode a x) = 0
  linarith
end P23081
