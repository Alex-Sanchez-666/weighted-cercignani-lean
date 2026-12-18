import TwoRegimes
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

open Metric
def partner (f : Density d) (v : Vel d) (a r : ℝ) :=
  {w : Vel d | ‖w‖ ≤ bath d ∧ a ≤ f w ∧ r ≤ ‖v-w‖}

variable {f : Density d} {a r H₀ : ℝ}

lemma partner_meas (hf : Measurable f) (v : Vel d) (a r : ℝ) :
    MeasurableSet (partner f v a r) :=
  (coreMeasSet _).inter ((measurableSet_le measurable_const hf).inter
    (measurableSet_le measurable_const (show Measurable (fun w : Vel d => ‖v-w‖) by fun_prop)))

theorem Gas.partner_mass (hf : Gas H₀ f)
    (ha : volBall d (bath d) * ENNReal.ofReal a ≤ ENNReal.ofReal (1/8))
    (v : Vel d) (hr : (∫⁻ w in closedBall v r, dens f w) ≤ ENNReal.ofReal (1/8)) :
    ENNReal.ofReal (1/2) ≤ ∫⁻ w in partner f v a r, dens f w := by
  have hh : slowMass f (bath d) ≤
      (∫⁻ w in partner f v a r, dens f w) +
      ((∫⁻ w in closedBall v r, dens f w) + volBall d (bath d) * ENNReal.ofReal a) := by
    rw [volBall,mul_comm _ (ENNReal.ofReal a),← setLIntegral_const,
      ← lintegral_indicator (partner_meas hf.meas _ _ _),
      ← lintegral_indicator measurableSet_closedBall,← lintegral_indicator measurableSet_closedBall,
      ← lintegral_add_left ((dens_meas hf.meas).indicator measurableSet_closedBall),
      ← lintegral_add_left ((dens_meas hf.meas).indicator (partner_meas hf.meas _ _ _))]
    apply lintegral_mono; intro w
    by_cases hw : ‖w‖ ≤ bath d
    swap
    · simp [coreFn,hw]
    rw [coreFn,indicator_of_mem (show w ∈ {w | ‖w‖ ≤ bath d} from hw)]
    rcases le_total r ‖v-w‖ with h|h
    · rcases le_total a (f w) with hu|hu
      · apply le_add_right
        exact (indicator_of_mem (show w ∈ partner f v a r from ⟨hw,hu,h⟩) _).ge
      apply le_add_left; apply le_add_left
      rw [indicator_of_mem (mem_closedBall_zero_iff.mpr hw)]
      exact ENNReal.ofReal_le_ofReal hu
    apply le_add_left; apply le_add_right
    rw [indicator_of_mem (mem_closedBall.mpr (by rw [dist_comm,dist_eq_norm]; exact h))]
  have hh' := hf.bath_mass.trans (hh.trans (add_le_add le_rfl (add_le_add hr ha)))
  apply (ENNReal.add_le_add_iff_right (ENNReal.add_ne_top.mpr
    ⟨ENNReal.ofReal_ne_top (r:=1/8), ENNReal.ofReal_ne_top (r:=1/8)⟩)).mp
  refine le_trans ?_ hh'
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

theorem positive_partners [NeZero d] (H₀ : ℝ) :
    ∃ a r : ℝ, 0 < a ∧ 0 < r ∧ ∃ c : ℝ≥0∞, 0 < c ∧ c ≠ ⊤ ∧
      ∀ {f : Density d}, Gas H₀ f → ∀ v, c ≤ volume (partner f v a r) := by
  have he : 0 < ENNReal.ofReal (1/8) := by positivity
  obtain ⟨a,ha,hA⟩ := small_real (volBall_fin d (bath d)) he
  obtain ⟨r,hr,hR⟩ := uniform_balls (d:=d) he H₀
  obtain ⟨c,hc,hC⟩ := small_real (ENNReal.ofReal_ne_top (r:=exp (1+4*H₀))) he
  refine ⟨a,r,ha,hr,_,ENNReal.ofReal_pos.mpr hc,ENNReal.ofReal_ne_top,?_⟩
  intro f hf v
  by_contra! hh
  have h₀ := hf.cap
  have hi := (hf.partner_mass hA v (hR hf v)).trans (hf.uniform (by positivity : 0 < 4*H₀) _)
  rw [show H₀/(4*H₀) = 1/4 by field_simp,mul_comm (volume _)] at hi
  have hj := hi.trans (add_le_add ((mul_le_mul_of_nonneg_left hh.le (zero_le _)).trans hC) le_rfl)
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
    ENNReal.ofReal_le_ofReal_iff (by norm_num)] at hj
  norm_num at hj

end P23081.V3

