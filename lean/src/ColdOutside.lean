import LandauIdentity
import WpEnergy
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {γ H₀ D₀ R S : ℝ}

def landSup (d : ℕ) (γ H₀ D₀ R : ℝ) :=
  ⨆ f : Density d, ⨆ _ : Gas H₀ f, ⨆ _ : landau γ f ≤ ENNReal.ofReal D₀, tailEnergy R f

def landCeiling (d : ℕ) (γ H₀ D₀ R : ℝ) := (landSup d γ H₀ D₀ R).toReal

lemma landSup_le (d : ℕ) (γ H₀ D₀ R : ℝ) : landSup d γ H₀ D₀ R ≤ d :=
  iSup_le fun _ => iSup_le fun h => iSup_le fun _ => h.tail_le R

lemma Gas.land_test {f : Density d} (hf : Gas H₀ f) (hb : landau γ f ≤ ENNReal.ofReal D₀)
    {c : ℝ} (h : ENNReal.ofReal c ≤ tailEnergy R f) :
    c ≤ landCeiling d γ H₀ D₀ R := by
  apply (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp
  rw [ENNReal.ofReal_toReal (ne_of_lt ((landSup_le _ _ _ _ _).trans_lt (by finiteness)))]
  exact h.trans (le_iSup_of_le f (le_iSup_of_le hf (le_iSup_of_le hb le_rfl)))

lemma cold_outside (d : ℕ) [NeZero d] :
    ∃ c : ℝ, 0 < c ∧ ∀ {R S τ a t : ℝ} {u : Vel d},
      2 ≤ R → 2*R ≤ S → ‖u‖ = S → Balanced d (d/t^2) S τ a t →
      ENNReal.ofReal (c*(a*S^2)) ≤ tailEnergy R (trial (cool t) u τ a t) := by
  obtain ⟨z,hz,hh⟩ := (isCompact_closedBall (0:Vel d) 2).exists_isMinOn
    (Metric.nonempty_closedBall.mpr (by norm_num)) (maxwell_cont (d:=d)).continuousOn
  let k := maxwell z
  have hk : 0 < k := maxwell_pos z
  have hv := ballVol_pos d zero_lt_one
  refine ⟨ballVol d 1 * (k/4),by positivity,?_⟩
  intro R S τ a t u hR hs hu b
  rw [mul_assoc,ENNReal.ofReal_mul hv.le,ballVol_ofReal,← volBall_center u,
    mul_comm (volume _),← setLIntegral_const]
  refine le_trans (setLIntegral_mono' measurableSet_closedBall ?_)
    (setLIntegral_le_lintegral _ _)
  intro x hx
  rw [Metric.mem_closedBall,dist_eq_norm] at hx
  have ht := norm_le_norm_sub_add u x
  rw [norm_sub_rev,hu] at ht
  have hl : R < ‖x‖ := by linarith
  rw [if_pos hl]
  apply ENNReal.ofReal_le_ofReal
  have hl' : k ≤ cool t (x-u) := by
    have hu : t • (x-u) ∈ Metric.closedBall (0:Vel d) 2 := by
      rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg (zero_le_one.trans b.low)]
      exact (mul_le_of_le_one_right (zero_le_one.trans b.low) hx).trans b.high
    exact (hh hu).trans (le_mul_of_one_le_left (maxwell_pos _).le (one_le_pow₀ b.low))
  have he := (mul_le_mul_of_nonneg_left hl' b.hot.le).trans (b.test_lower (cold_pop b.low) u x).2
  have hi := pow_le_pow_left₀ (by linarith : 0 ≤ S/2) (by linarith : S/2 ≤ ‖x‖) 2
  linarith only [mul_le_mul hi he (mul_pos b.hot hk).le (sq_nonneg _)]

end P23081.V3

