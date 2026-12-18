import SmallHeat
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

def energySup (d : ℕ) (B : Kernel) (H₀ D₀ R : ℝ) :=
  ⨆ f : Density d, ⨆ _ : Gas H₀ f, ⨆ _ : diss B f ≤ ENNReal.ofReal D₀, tailEnergy R f

def energyCeiling (d : ℕ) (B : Kernel) (H₀ D₀ R : ℝ) :=
  (energySup d B H₀ D₀ R).toReal

variable {B : Kernel} {H₀ D₀ R : ℝ} {f : Vel d → ℝ}

lemma Gas.tail_le (hf : Gas H₀ f) (R : ℝ) : tailEnergy R f ≤ d := by
  rw [← hf.energyE]
  apply lintegral_mono
  intro v
  dsimp only [dens]
  split_ifs
  · rw [ENNReal.ofReal_mul (sq_nonneg _)]
  exact zero_le _

lemma energy_sup_le (d : ℕ) (B : Kernel) (H₀ D₀ R : ℝ) :
    energySup d B H₀ D₀ R ≤ d := by
  exact iSup_le fun _ => iSup_le fun h => iSup_le fun _ => h.tail_le R

lemma sup_energy_fin (d : ℕ) (B : Kernel) (H₀ D₀ R : ℝ) :
    energySup d B H₀ D₀ R ≠ ⊤ :=
  ne_of_lt ((energy_sup_le d B H₀ D₀ R).trans_lt (by finiteness))

lemma Gas.test_energy (hf : Gas H₀ f) (hb : diss B f ≤ ENNReal.ofReal D₀)
    {c : ℝ} (h : ENNReal.ofReal c ≤ tailEnergy R f) :
    c ≤ energyCeiling d B H₀ D₀ R := by
  apply (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp
  rw [ENNReal.ofReal_toReal (sup_energy_fin _ _ _ _ _)]
  exact h.trans (le_iSup_of_le f (le_iSup_of_le hf (le_iSup_of_le hb le_rfl)))

lemma Population.outside {g : Vel d → ℝ} {e : ℝ} (h : Population g e) :
    ∃ c : ℝ, 0 < c ∧ ∀ {R S τ a t : ℝ} {u : Vel d},
      2 ≤ R → 2*R ≤ S → ‖u‖ = S → Balanced d e S τ a t →
      ENNReal.ofReal (c*(a*S^2)) ≤ tailEnergy R (trial g u τ a t) := by
  obtain ⟨k,hk,hh⟩ := h.local_floor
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
  have he := (mul_le_mul_of_nonneg_left (hh (x-u) hx) b.hot.le).trans (b.test_lower h u x).2
  have hi := pow_le_pow_left₀ (by linarith : 0 ≤ S/2) (by linarith : S/2 ≤ ‖x‖) 2
  linarith only [mul_le_mul hi he (mul_pos b.hot hk).le (sq_nonneg _)]

end P23081.V3

