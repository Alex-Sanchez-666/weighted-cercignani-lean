import WindowMarginal
open MeasureTheory Real Set Filter
namespace P23081
variable {g : R3 → ℝ} {x y : R3}
open scoped Classical NNReal ContDiff
variable {K : Kernel} {k R H D ν r t : ℝ} {w : ℝ → ℝ}

def WindowFamily (K : Kernel) (k : ℝ) :=
  ∀ H : ℝ, 1 ≤ H → ∃ R D w, TailWindow K k H R D w

theorem isotropicWindow (K : Kernel) : WindowFamily (isotropicKernel K) K.γ := by
  intro H hH
  have hp := Real.pi_pos
  refine ⟨max 1 (2*(H*π)),2,fun _ => 1/2,hH,le_max_left _ _,by norm_num,measurable_const,
    fun _ _ => ⟨by norm_num,le_rfl⟩,?_,?_⟩
  · intro r hr
    linarith [(max_le_iff.mp hr).2]
  intro r hr t ht
  have hh := (max_le_iff.mp hr).1
  have h0 : 0 < r := by linarith
  have ht' : t ≤ π/2 := by
    linarith [ht.2,sin_pi_div_two,sin_le (by positivity : (0:ℝ) ≤ π/2)]
  have he := mul_le_sin (by linarith [ht.1] : 0 ≤ t) ht'
  have hu : 1/π ≤ sin t := le_trans (by rw [div_mul_eq_mul_div]; gcongr; linarith [ht.1]) he
  change r^K.γ/(1/2*(2*π)) ≤ 2*(r^K.γ * |(1/4+1/4)*sin t|)
  rw [show (1:ℝ)/2*(2*π) = π by ring,div_eq_mul_one_div]
  have hd : 1/π ≤ 2*|(1/4+1/4)*sin t| := by linarith [le_abs_self ((1/4+1/4)*sin t)]
  rw [mul_left_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left hd (by positivity)
end P23081
