import WpIndices
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {ν p γ η : ℝ} {χ : ℝ → ℝ}

lemma Window.profiles (h : Window d ν p χ) (γ : ℝ) :
    Profile (rawA d (windowB d ν p χ) γ) ∧ Profile (rawK d (windowB d ν p χ) γ) := by
  have hi := h.floor.law
  exact ⟨(h.count_rate γ).profile (power_profile _) (hi.rawA_meas _),
    (h.log_rate γ).profile ((log_rate_profile.sum (power_profile _)).ramp γ) (hi.rawK_meas _)⟩

lemma Window.qprofile (h : Window d ν p χ) (γ : ℝ) (he : η ≤ 2) :
    Profile (rawQ d (windowB d ν p χ) (momentCost η) γ) :=
  (h.moment_rate γ he).profile (power_profile _)
    ((moment_charge _ _ _).raw_meas h.floor.law γ)

lemma growth_log (q : ℝ) (hq : 0 < q) :
    RayCmp (fun x => logRate x + x^q) (power q) := by
  constructor
  · refine ⟨2+1/q,by positivity,?_⟩
    intro r hr
    have hi := Real.log_le_rpow_div (zero_le_one.trans hr) hq
    dsimp only
    rw [logRate,power,add_mul,div_mul_eq_mul_div,one_mul]
    linarith [Real.one_le_rpow hr hq.le]
  refine ⟨1,zero_lt_one,?_⟩
  intro r hr
  rw [one_mul]
  exact le_add_of_nonneg_left (log_rate_profile.pos r hr).le

lemma steady_log (q : ℝ) (hq : q ≤ 0) :
    RayCmp (fun x => logRate x + x^q) logRate := by
  constructor
  · refine ⟨2,by norm_num,?_⟩
    intro r hr
    unfold logRate
    linarith [Real.rpow_le_one_of_one_le_of_nonpos hr hq,log_nonneg hr]
  refine ⟨1,zero_lt_one,?_⟩
  intro r hr
  rw [one_mul]
  exact le_add_of_nonneg_right (Real.rpow_nonneg (zero_le_one.trans hr) _)

lemma scale_logRate : PowerScale logRate 0 := by
  have hl : PowerScale log 0 := by simpa using pure_log_scale 1 zero_le_one
  apply hl.of_cmp
  constructor
  · refine ⟨2,by norm_num,?_⟩
    filter_upwards [tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ))] with r hr
    unfold logRate; linarith
  exact ⟨1,zero_lt_one,Eventually.of_forall fun x => by rw [one_mul]; unfold logRate; linarith⟩

lemma scale_log_sum (q : ℝ) :
    PowerScale (fun x => logRate x + x^q) (max 0 q) := by
  rcases le_or_gt q 0 with h|h
  · rw [max_eq_left h]; exact scale_logRate.of_cmp (steady_log q h).cmp
  rw [max_eq_right h.le]; exact (growth_log q h).cmp.scaling

lemma Window.kinetic (h : Window d ν p χ) (γ : ℝ) :
    PowerScale (rawK d (windowB d ν p χ) γ) (γ+2-wpCritical ν p) := by
  rw [← wp_critical_eq]
  exact ((scale_log_sum _).ramp γ).of_cmp (h.log_rate γ).cmp

end P23081.V3

