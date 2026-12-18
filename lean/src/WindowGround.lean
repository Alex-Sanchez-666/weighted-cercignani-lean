import WindowPolarMeasure
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

def midFront := Ioc (1/2:ℝ) 1
def midFactor (d : ℕ) := (sin (1/2))^(d-2)

lemma mid_meas : MeasurableSet midFront := measurableSet_Ioc
lemma mid_area : 0 < volume midFront := by
  rw [midFront,Real.volume_Ioc]; exact ENNReal.ofReal_pos.mpr (by norm_num)

lemma mid_sector : midFront ⊆ sector (1/2) :=
  fun _ hx => ⟨hx.1.le,hx.2.trans front_interval⟩

lemma mid_front : midFront ⊆ front :=
  fun _ hx => ⟨by linarith [hx.1],hx.2.trans front_interval⟩

lemma mid_pos (d : ℕ) : 0 < midFactor d :=
  pow_pos (Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [front_interval])) _

variable {ν p r s θ : ℝ} {χ F : ℝ → ℝ}

lemma Window.midpoint (h : Window d ν p χ) (hr : 0 < r) (ht : θ ∈ midFront) :
    midFactor d ≤ polarWeight d (windowB d ν p χ r) θ := by
  have hs := Real.sin_pos_of_pos_of_lt_pi (by norm_num : (0:ℝ) < 1/2)
    (by linarith [front_interval])
  apply le_trans (pow_le_pow_left₀ hs.le (sector_sin (by norm_num) mid_sector θ ht) (d-2))
  exact le_mul_of_one_le_left (le_trans (mid_pos d).le
    (pow_le_pow_left₀ hs.le (sector_sin (by norm_num) mid_sector θ ht) (d-2)))
    (h.base hr (mid_front ht))

theorem Window.floor (h : Window d ν p χ) :
    AngularFloor d (windowB d ν p χ) :=
  ⟨⟨window_meas d ν p h.meas,fun _ hr => h.angular hr⟩,h.second,
    midFront,1/2,midFactor d,by norm_num,mid_pos d,mid_meas,mid_area,
    mid_sector,fun _ hr _ ht => h.midpoint hr ht⟩

def logRate (x : ℝ) := 1+log x

structure AngularRate (F L : ℝ → ℝ) : Prop extends KickShape F where
  pos : ∀ s, 1 ≤ s → 0 < L s
  floor : ∀ s, 1 ≤ s → ∀ θ ∈ midFront, L s ≤ 9 * F (s*θ)
  high : ∃ C : ℝ, 0 < C ∧ ∀ s, 1 ≤ s → ∀ θ ∈ front, F (s*θ) ≤ C*L s

lemma lower_mid (hf : KickShape F) (hs : 1 ≤ s) (ht : θ ∈ midFront) :
    1 ≤ 8 * F (s*θ) := by
  have hh : 1/2 ≤ s*θ := ht.1.le.trans (le_mul_of_one_le_left
    (by linarith [ht.1]) hs)
  have hi : 1/4 ≤ countKick (s*θ) := le_min (by norm_num) (by nlinarith)
  linarith [hf.lower (s*θ)]

lemma count_rate : AngularRate countKick (fun _ => 1) := by
  refine ⟨count_shape,fun _ _ => zero_lt_one,?_,1,zero_lt_one,?_⟩
  · intro s hs θ hθ; linarith [lower_mid count_shape hs hθ]
  intro s hs θ hθ
  rw [one_mul]
  exact min_le_left _ _

lemma log_rate : AngularRate logKick logRate := by
  have hh : 0 ≤ log (1+(π/2)^2) := log_nonneg (le_add_of_nonneg_right (sq_nonneg _))
  refine ⟨log_shape,fun _ hs => add_pos_of_pos_of_nonneg zero_lt_one (log_nonneg hs),
    ?_,log (1+(π/2)^2)+2,by linarith,?_⟩
  · intro s hs θ ht
    have hi : s/2 ≤ s*θ := by
      linarith [mul_le_mul_of_nonneg_left ht.1.le (zero_le_one.trans hs)]
    have hj : log s ≤ logKick (s*θ) :=
      Real.log_le_log (zero_lt_one.trans_le hs) (by linarith [sq_nonneg (s*θ-1)])
    unfold logRate; linarith [lower_mid log_shape hs ht]
  intro s hs θ ht
  have hp := zero_lt_one.trans_le hs
  apply le_trans (Real.log_le_log (by positivity : 0 < 1+(s*θ)^2)
    (show 1+(s*θ)^2 ≤ (1+(π/2)^2)*s^2 by
      rw [mul_pow]
      linarith [one_le_pow₀ hs (n:=2),
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1.le ht.2 2) (sq_nonneg s)]))
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,logRate]
  norm_num; nlinarith [log_nonneg hs]

end P23081.V3

