import TestMoments
import ProductSuffices
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

structure Capped (L : ℝ) (f : Density d) : Prop extends NormalGas f where
  pos : ∀ v, 0 ≤ f v
  top : ∀ᵐ v, f v ≤ L * maxwell v

variable {L : ℝ} {f : Density d}

theorem Capped.gas (h : Capped L f) (hd : 2 ≤ d) (hl : 1 < L) :
    Gas ((L+1)^2) f := by
  haveI : NeZero d := ⟨by omega⟩
  have hp := zero_lt_one.trans hl
  have hs : Stats f 1 d := ⟨h.meas,h.pos,h.massInt,h.mass,h.energyInt,h.energy⟩
  refine ⟨hd,by positivity,h.meas,h.pos,h.massInt,h.mass,hs.momentum,?_,
    h.energyInt,h.energy,?_⟩
  · apply ext_inner_left ℝ
    intro b
    rw [← integral_inner hs.momentum,inner_zero_right]
    simpa only [real_inner_smul_right,mul_comm] using h.first b
  calc
    _ ≤ ∫⁻ v : Vel d, ENNReal.ofReal ((L+1)^2) * mm v := by
      apply lintegral_mono_ae
      filter_upwards [h.top] with v hv
      have hm := maxwell_pos v
      have hu := (div_le_iff₀ hm).mpr hv
      have hn := div_nonneg (h.pos v) hm.le
      have hh := (phi_below hn).trans (show (f v/maxwell v-1)^2 ≤ (L+1)^2 from
        sq_le_sq' (by linarith) (by linarith))
      rw [power,Real.rpow_zero,one_mul,mm,← ENNReal.ofReal_mul (sq_nonneg _),mul_comm (_^2)]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hh hm.le)
    _ = _ := by rw [lintegral_const_mul _ mm_meas, mm_mass, mul_one]

lemma bounded_ratio_phi {x t : ℝ} (hl : 1 < L) (ht : 0 < t)
    (hx : 0 ≤ x) (hu : x ≤ L*t) :
    t*phi (x/t) ≤ (9+4*log L) * (√x - √t)^2 := by
  have hh := log_pos hl
  rcases le_or_gt (x/t) 4 with h|h
  · exact (moderate_mx ht hx h).trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
  obtain ⟨hb,hb'⟩ := high_mx ht hx h
  apply hb.trans
  have he := log_le_log (by linarith : 0 < x/t) ((div_le_iff₀ ht).mpr hu)
  linarith [mul_le_mul_of_nonneg_left he hx, mul_le_mul_of_nonneg_right hb' hh.le,
    sq_nonneg (√x - √t)]

end P23081.V3

