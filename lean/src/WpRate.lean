import RayProfiles
import WpWidth
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {ν p a : ℝ} {χ F L : ℝ → ℝ}

def wpMean (d : ℕ) (ν p a : ℝ) (χ F : ℝ → ℝ) (r : ℝ) :=
  angularValue (beta d (windowB d ν p χ r)) F (r^a)
def wpRate (ν p a : ℝ) (L : ℝ → ℝ) (r : ℝ) :=
  L (r^a) + r^(windowIndex ν p a)

lemma Window.upper_rate (h : Window d ν p χ) (hf : AngularRate F L) (ha : 0 ≤ a) :
    RayLe (wpMean d ν p a χ F) (wpRate ν p a L) := by
  obtain ⟨C,hC,hU⟩ := hf.high
  have hk := kick_coef_pos h.index h.finite
  refine ⟨π/2*C+kickCoef ν,by positivity,?_⟩
  intro r hr
  have h0 := zero_lt_one.trans_le hr
  have hs := Real.one_le_rpow hr ha
  have hS := zero_lt_one.trans_le hs
  have hp := hf.pos _ hs
  apply le_trans (h.top h0 hf.toKickShape (hU _ hs))
  have ht := (hf.truncated_bound h.index h.finite hS (h.size h0).1.le).2
  have hu := ht.trans (mul_le_mul_of_nonneg_left
    (main_wp h.narrow h.finite hr a).1 hk.le)
  unfold wpRate
  linarith only [hu,mul_pos hk hp,
    show 0 < π/2*C*r^(windowIndex ν p a) by positivity]

lemma Window.rate (h : Window d ν p χ) (hf : AngularRate F L) (ha : 0 ≤ a) :
    RayCmp (wpMean d ν p a χ F) (wpRate ν p a L) := by
  have hk := mid_pos d
  have hm := angleFactor_pos d
  have he : 0 < narrowCoef p := by unfold narrowCoef; positivity
  have hd := sub_pos.mpr h.finite
  let D := (narrowCoef p)^(2-ν) * (2*(2-ν))
  have hD : 0 < D := by unfold D; positivity
  refine ⟨h.upper_rate hf ha,18/midFactor d + D/angleFactor d,by positivity,?_⟩
  intro r hr
  have h0 := zero_lt_one.trans_le hr
  have hs := Real.one_le_rpow hr ha
  have hS := zero_lt_one.trans_le hs
  have h₁ := hf.base_low h h0 hs
  have hl := (h.size h0).1
  have hu := (h.size h0).2
  have h₂ := compare_low hf.toKickShape (h.angular h0) (r^a)
    (by positivity : 0 ≤ width p r/2) (by linarith) h.finite (fun _ hx => h.inner h0 hx)
  have ht := (hf.truncated_bound h.index h.finite hS
    (by positivity : 0 ≤ width p r/2)).1
  have hj := (main_wp h.narrow h.finite hr a).2.trans
    (mul_le_mul_of_nonneg_left ht (by positivity))
  rw [wpRate,wpMean,add_mul]
  apply add_le_add
  · rw [div_mul_eq_mul_div,le_div_iff₀ hk]
    linarith only [h₁]
  rw [div_mul_eq_mul_div,le_div_iff₀ hm]
  have hx := mul_le_mul_of_nonneg_left h₂ hD.le
  unfold D at *
  linarith only [mul_le_mul_of_nonneg_right hj hm.le,hx]

end P23081.V3

