import WindowBounds
open MeasureTheory Real Set Filter
namespace P23081
variable {g : R3 → ℝ} {x y : R3}
open scoped Classical NNReal ContDiff
variable {K : Kernel} {k R H D ν r t : ℝ} {w : ℝ → ℝ}

noncomputable def windowJump (g : R3 → ℝ) (z : Phase) := ENNReal.ofReal (inc g z ^ 2)

theorem windowJumpMeas (hg : Measurable g) : Measurable (windowJump g) := by
  have := jump_meas
  unfold windowJump inc
  fun_prop

theorem windowAlgebra (a b c d : ℝ) :
    ENNReal.ofReal (a^2) ≤ 4*(ENNReal.ofReal ((c+d-a-b)^2) + ENNReal.ofReal (b^2) +
      ENNReal.ofReal (c^2)+ENNReal.ofReal (d^2)) := by
  rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
    ← ENNReal.ofReal_add (by positivity) (sq_nonneg _),
    ← ENNReal.ofReal_add (by positivity) (sq_nonneg _),
    show (4:ENNReal) = ENNReal.ofReal 4 by norm_num,← ENNReal.ofReal_mul (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  have hh (x y z t : ℝ) : (x+y+z+t)^2 ≤ 4*(x^2+y^2+z^2+t^2) := by
    nlinarith [sq_nonneg (x-y),sq_nonneg (x-z),sq_nonneg (x-t),sq_nonneg (y-z),
      sq_nonneg (y-t),sq_nonneg (z-t)]
  linarith only [hh (-(c+d-a-b)) (-b) c d]

theorem TailWindow.pointwise (h : TailWindow K k H R D w) (g : R3 → ℝ) :
    ∀ᵐ z ∂windowMeasure K k R w,
      windowTest g (outerSpeed (R+1)) unitSpeed z.1 ≤
        4*(windowJump g z + windowTest g unitSpeed univ (relabel (pairMap z)).1 +
          windowTest g univ (outerSpeed (H-1)) (exchange (pairMap z)).1 +
          windowTest g univ (outerSpeed (H-1)) (relabel (exchange (pairMap z))).1) := by
  filter_upwards [h.outputs] with z hz
  by_cases he : z.1 ∈ outerSpeed (R+1) ×ˢ unitSpeed
  · obtain ⟨h1,h2⟩ := hz (by simpa [unitSpeed,Metric.mem_closedBall] using he.2)
    unfold windowTest
    rw [indicator_of_mem he,indicator_of_mem (show (relabel (pairMap z)).1 ∈ unitSpeed ×ˢ univ
      from ⟨he.2,mem_univ _⟩),indicator_of_mem (show (exchange (pairMap z)).1 ∈
      univ ×ˢ outerSpeed (H-1) from ⟨mem_univ _,h2⟩),indicator_of_mem
      (show (relabel (exchange (pairMap z))).1 ∈ univ ×ˢ outerSpeed (H-1)
        from ⟨mem_univ _,h1⟩)]
    exact windowAlgebra (g z.1.1) (g z.1.2) (g (z.1.1+jump z)) (g (z.1.2-jump z))
  rw [windowTest,indicator_of_notMem he]
  exact zero_le _
end P23081
