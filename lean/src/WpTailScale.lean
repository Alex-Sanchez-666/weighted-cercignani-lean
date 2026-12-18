import WpCriteria
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

def remaining (P : ℝ → ℝ) (r : ℝ) := 1/(1+P r)
variable {P Q : ℝ → ℝ} {p ν γ : ℝ}

lemma reciprocal_scale (hp : ∀ᶠ s in atTop, 0 ≤ P s) (hq : ∀ᶠ s in atTop, 0 ≤ Q s)
    (h : Below P (fun s => 1+Q s)) :
    Below (remaining Q) (remaining P) := by
  obtain ⟨C,hc,h⟩ := h
  refine ⟨1+C,by positivity,?_⟩
  filter_upwards [hp,hq,h] with x hx hy hz
  rw [remaining,remaining,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

lemma remaining_le (h : Below P Q) (hp : ∀ᶠ s in atTop, 0 ≤ P s)
    (hq : ∀ᶠ s in atTop, 0 ≤ Q s) :
    Below (remaining Q) (tailScale P) := by
  apply reciprocal_scale ((lower_tail_bounds hp).mono fun _ h => h.1) hq
  obtain ⟨C,hc,h⟩ := h
  refine ⟨C,hc,?_⟩
  filter_upwards [lower_tail_bounds hp,h] with x hx hy
  exact hx.2.1.trans (hy.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hc.le))

lemma tail_comparison (h : Comparable P Q) (hp : ∀ᶠ s in atTop, 0 ≤ P s)
    (hq : ∀ᶠ s in atTop, 0 ≤ Q s)
    (ht : MonotoneOn Q (Ici 1) ∨ Below Q (power 0)) :
    Comparable (tailScale P) (remaining Q) := by
  refine ⟨?_,remaining_le h.1 hp hq⟩
  apply reciprocal_scale hq ((lower_tail_bounds hp).mono fun _ h => h.1)
  rcases ht with hm|hb
  · obtain ⟨C,hc,hi⟩ := h.2
    obtain ⟨r,hr⟩ := eventually_atTop.mp hi
    refine ⟨C,hc,?_⟩
    filter_upwards [eventually_ge_atTop r,eventually_ge_atTop (1:ℝ),lower_tail_bounds hp]
      with R hR hv hh
    obtain ⟨s,hs,hk⟩ := hh.2.2
    rw [add_comm 1]
    exact (hm hv (hv.trans hs) hs).trans ((hr s (hR.trans hs)).trans
      (mul_le_mul_of_nonneg_left hk hc.le))
  obtain ⟨C,hc,h⟩ := hb
  refine ⟨C,hc,?_⟩
  filter_upwards [lower_tail_bounds hp,h] with x hx hy
  exact hy.trans (mul_le_mul_of_nonneg_left
    (by rw [power,Real.rpow_zero]; linarith [hx.1]) hc.le)

lemma wp_weight_pos (γ ν p : ℝ) :
    ∀ᶠ s in atTop, 0 ≤ windowWeight γ ν p s := by
  filter_upwards [eventually_ge_atTop (1:ℝ)] with s hs
  have hh : 0 ≤ log (exp 1+s) := log_nonneg (by linarith [exp_pos 1])
  unfold windowWeight
  split <;> positivity

lemma wp_weight_mono (hg : wpCritical ν p ≤ γ) :
    MonotoneOn (windowWeight γ ν p) (Ici 1) := by
  intro x hx y hy hxy
  have he : 1 ≤ x := hx
  apply mul_le_mul (Real.rpow_le_rpow (by linarith : (0:ℝ) ≤ 1+x)
    (by linarith : 1+x ≤ 1+y) (sub_nonneg.mpr hg))
  · split
    · exact le_rfl
    exact Real.log_le_log (by linarith [exp_pos 1]) (by linarith)
  · split
    · exact zero_le_one
    exact Real.log_nonneg (by linarith [exp_pos 1])
  exact Real.rpow_nonneg (by linarith) _

end P23081.V3

