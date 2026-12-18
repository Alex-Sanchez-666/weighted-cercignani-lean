import TableProfiles
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

def windowB (d : ℕ) (ν p : ℝ) (χ : ℝ → ℝ) : Kernel :=
  fun r θ => 1 + θ^(-((d:ℝ)-1)-ν)*χ ((1+r)^p*θ)

def width (p r : ℝ) := 1/(1+r)^p
def angleFactor (d : ℕ) := (2/π)^(d-2)

structure Window (d : ℕ) (ν p : ℝ) (χ : ℝ → ℝ) : Prop where
  dim : 2 ≤ d
  index : 0 < ν
  finite : ν < 2
  narrow : 0 < p
  meas : Measurable χ
  range : ∀ x, 0 ≤ x → 0 ≤ χ x ∧ χ x ≤ 1
  start : ∀ x, 0 ≤ x → x ≤ 1/2 → χ x = 1
  stop : ∀ x, 1 ≤ x → χ x = 0

variable {ν p r θ : ℝ} {χ : ℝ → ℝ}

lemma window_meas (d : ℕ) (ν p : ℝ) (hm : Measurable χ) :
    Measurable (uncurry (windowB d ν p χ)) := by
  unfold uncurry windowB
  exact measurable_const.add ((measurable_snd.pow_const _).mul (hm.comp (by fun_prop)))

lemma Window.size (h : Window d ν p χ) (hr : 0 < r) :
    0 < width p r ∧ width p r ≤ 1 := by
  rw [width]
  exact ⟨by positivity,div_le_self zero_le_one
    (Real.one_le_rpow (by linarith) h.narrow.le)⟩

lemma Window.base (h : Window d ν p χ) (hr : 0 < r) (ht : θ ∈ front) :
    1 ≤ windowB d ν p χ r θ := by
  have hh := ht.1
  exact le_add_of_nonneg_right (mul_nonneg (by positivity) (h.range _ (by positivity)).1)

lemma angleFactor_pos (d : ℕ) : 0 < angleFactor d := by unfold angleFactor; positivity

lemma singular_identity (hd : 2 ≤ d) (ν : ℝ) (ht : 0 < θ) :
    θ^(-((d:ℝ)-1)-ν) * θ^(d-2) = θ^(-1-ν) := by
  rw [← Real.rpow_natCast,← Real.rpow_add ht,Nat.cast_sub hd,Nat.cast_ofNat]
  ring_nf

lemma Window.majorant (h : Window d ν p χ) (hr : 0 < r) (ht : θ ∈ front) :
    polarWeight d (windowB d ν p χ r) θ ≤ 1 + θ^(-1-ν) := by
  have hh := ht.1
  have hs := (Real.sin_pos_of_mem_Ioo (front_sub ht)).le
  rw [polarWeight,windowB,add_mul,one_mul,← singular_identity h.dim ν hh]
  apply add_le_add (pow_le_one₀ hs (Real.sin_le_one _))
  apply mul_le_mul (mul_le_of_le_one_right (by positivity) (h.range _ (by positivity)).2)
    (pow_le_pow_left₀ hs (Real.sin_le hh.le) _) (by positivity) (by positivity)

lemma Window.inner (h : Window d ν p χ) (hr : 0 < r)
    (ht : θ ∈ Ioc 0 (width p r / 2)) :
    angleFactor d * θ^(-1-ν) ≤ polarWeight d (windowB d ν p χ r) θ := by
  have hp := ht.1
  have ha : (1+r)^p*θ ≤ 1/2 := by
    have hi := (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mp ht.2
    linarith [(le_div_iff₀ (by positivity : 0 < (1+r)^p)).mp hi]
  have hl := (interval_front (show width p r / 2 ≤ 1 by linarith [(h.size hr).2]) ht).2
  have hs := (Real.sin_pos_of_pos_of_lt_pi hp (by linarith [pi_pos])).le
  rw [polarWeight,windowB,h.start _ (by positivity) ha,mul_one,← singular_identity h.dim ν hp,
    mul_left_comm,angleFactor,← mul_pow]
  exact mul_le_mul (le_add_of_nonneg_left zero_le_one)
    (pow_le_pow_left₀ (by positivity) (Real.mul_le_sin hp.le hl) _) (by positivity) (by positivity)

end P23081.V3

