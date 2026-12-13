import SlabVolume
open MeasureTheory Real Set Filter
open scoped Classical
namespace P23081
variable {s : ℕ} {d t M : ℝ} {p q : TreeField}
variable {x : GasTuple s} {Y : ℝ → GasTuple s} {L : Set (GasTuple s)} {i : Fin s} {w : R3}
variable {h : R3 → ℝ} {T e A B : ℝ} {f : GasField}

variable {v n : R3} {r : ℝ}
variable {ρ η : ℝ} {j : Fin s}
open Metric

theorem surfaceBand (hv : ‖v‖ = 1) (η : ℝ) :
    surface (narrowBand v 0 η) ≤ ENNReal.ofReal (4*η) * volume (closedBall (0:R3) 3) := by
  let E := ballBand 2 v 0 (2*η)
  have hm : MeasurableSet E := ballBandMeas _ _ _ _
  have hh : volume E ≤ ENNReal.ofReal (4*η) * volume (closedBall (0:R3) 3) := by
    simpa only [show (2:ℝ)*(2*η) = 4*η by ring,show (2:ℝ)+1 = 3 by norm_num] using slabVolume hv 2 0 (2*η)
  refine le_trans ?_ hh
  let F := E.indicator (fun _ => (1 : ENNReal))
  have he : (∫⁻ z, F z) = volume E := by
    unfold F
    rw [lintegral_indicator hm,setLIntegral_one]
  rw [← he,sphereRadial (measurable_const.indicator hm)]
  have ht : (∫⁻ _r in Ioc (1:ℝ) 2, surface (narrowBand v 0 η)) = surface (narrowBand v 0 η) := by
    rw [setLIntegral_const,volume_Ioc]; norm_num
  refine le_trans ht.ge (le_trans ?_ (lintegral_mono_set (show Ioc (1:ℝ) 2 ⊆ Ioi 0 from
    fun r hr => zero_lt_one.trans hr.1)))
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  have h1 : 1 ≤ ENNReal.ofReal (r^2) := by
    rw [ENNReal.one_le_ofReal]; nlinarith [hr.1]
  refine le_trans ?_ (le_mul_of_one_le_left' h1)
  have hl : (∫⁻ n, (narrowBand v 0 η).indicator (fun _ => (1:ENNReal)) n ∂surface) =
      surface (narrowBand v 0 η) := by
    rw [lintegral_indicator (narrowMeas _ _ _),setLIntegral_one]
  rw [← hl]
  apply lintegral_mono_ae
  filter_upwards [surfaceUnit] with n hn
  by_cases hb : n ∈ narrowBand v 0 η
  · have hu : r • n ∈ E := by
      constructor
      · rw [mem_closedBall,dist_zero_right,norm_smul,hn,mul_one,Real.norm_eq_abs,abs_of_pos (zero_lt_one.trans hr.1)]
        exact hr.2
      change |inner ℝ (r • n) v - 0| ≤ 2*η
      have ha : |inner ℝ n v| ≤ η := by simpa [narrowBand] using hb
      rw [sub_zero,real_inner_smul_left,abs_mul,abs_of_pos (zero_lt_one.trans hr.1)]
      exact mul_le_mul hr.2 ha (abs_nonneg _) (by norm_num)
    simp [F,hu,hb]
  simp [hb]
end P23081
