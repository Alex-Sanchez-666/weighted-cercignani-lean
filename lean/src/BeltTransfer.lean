import AdaptiveBelts
import BeltPrice
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {ν δ t γ Γ L r H₀ : ℝ} {S : ℝ → ℝ} {f : Density d} {F : Phase d → ℝ}

lemma fluctuating_pair (B : Kernel) (hf : ∀ v, 0 ≤ f v) :
    dirForm B (fluctPair f) = dirForm B (rootPair f) := by
  refine lintegral_congr fun v => lintegral_congr fun w => lintegral_congr fun σ => ?_
  simp only [deltaSq,fluctPair,fluct,rootPair,after,maxwell_product v w _ (unit_dir σ),
    sub_sub_sub_cancel_right,Real.sqrt_mul (hf _)]

variable {D : ℝ≥0∞} {q : ℝ}

lemma grazing_path (a : GrazingBound γ ν f D) (hf : Gas H₀ f) (hn : ν ≤ 2)
    (hL : 1 ≤ L) (hq : q ≤ γ+ν) (hp : Profile (power q)) (n : ℝ≥0∞) :
    (∫⁻ z, bandWt (power q) n L (radius z.1) * deltaSq (fluctPair f) z
      ∂pathEvents d (adaptiveBelt d ν (followScale L)) L) ≤
        (ENNReal.ofReal (L^2) * pathPrice d L) * D := by
  have hs := follow_small hL
  have hb := hs.family hf.dim ν
  have hl : 0 < L := by linarith
  let c := ENNReal.ofReal (L^2)
  have hc : c ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity : 0 < L^2)).ne'
  have ht : c ≠ ⊤ := ENNReal.ofReal_ne_top
  have hw := hp.band_meas n L
  have hk := hb.path_control γ hL (hw.const_mul c⁻¹)
    (by intro r _ hr; simp [bandWt,not_le.mpr hr]) (fun _ hr => belt_charge d γ hn hL hq n hr)
    (fluctPair_meas hf.meas)
  rw [fluctuating_pair _ hf.pos] at hk
  have he := hk.trans (mul_le_mul_of_nonneg_left (a _ hs) (zero_le _))
  rw [mul_assoc]
  apply (ENNReal.inv_mul_le_iff hc ht).mp
  rw [← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hc)]
  simpa only [c,mul_assoc] using he

end P23081.V3

