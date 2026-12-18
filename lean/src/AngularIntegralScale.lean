import ArcDoubling
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {G : ℝ → ℝ≥0∞} {ν t δ : ℝ}

def arcSing (G : ℝ → ℝ≥0∞) (ν θ : ℝ) := ENNReal.ofReal (θ^(-1-ν)) * G θ
def cumulative (G : ℝ → ℝ≥0∞) (ν t : ℝ) := ∫⁻ θ in Ioo 0 t, arcSing G ν θ
def annular (G : ℝ → ℝ≥0∞) (ν t : ℝ) := ∫⁻ θ in Ioo t (2*t), arcSing G ν θ

lemma cumulative_mono (G : ℝ → ℝ≥0∞) (ν : ℝ) : Monotone (cumulative G ν) :=
  fun _ _ h => lintegral_mono_set (Ioo_subset_Ioo_right h)

lemma arcSing_double (hv : ∀ x, G (2*x) ≤ 4 * G x) (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    ENNReal.ofReal |(2:ℝ)| * arcSing G ν (2*x) ≤ ENNReal.ofReal ((2:ℝ)^(2-ν)) * arcSing G ν x := by
  unfold arcSing
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hv x) (zero_le _)) (zero_le _)).trans_eq ?_
  rw [Real.mul_rpow (by norm_num) hx.le,ENNReal.ofReal_mul (by positivity),
    abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have he : (2:ℝ)^(2-ν) = 2 * 2^(-1-ν)*4 := by
    rw [show (2:ℝ)-ν = (-1-ν)+3 by ring,Real.rpow_add (by norm_num)]
    norm_num
    ring
  rw [he,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_ofNat,ENNReal.ofReal_ofNat]
  ring

lemma cumulative_double (hv : ∀ x, G (2*x) ≤ 4 * G x) (ν t : ℝ) :
    cumulative G ν (2*t) ≤ ENNReal.ofReal ((2:ℝ)^(2-ν)) * cumulative G ν t := by
  have hI : (fun x : ℝ => 2*x) '' Ioo 0 t = Ioo 0 (2*t) := by
    ext x
    constructor
    · rintro ⟨y,⟨hy,hy'⟩,rfl⟩
      exact ⟨by linarith,by linarith⟩
    rintro ⟨hx,hx'⟩
    exact ⟨x/2,⟨by linarith,by linarith⟩,by ring⟩
  have hf (x : ℝ) (_ : x ∈ Ioo 0 t) :
      HasDerivWithinAt (fun x : ℝ => 2*x) 2 (Ioo 0 t) x := by
    simpa using ((hasDerivAt_id' x).const_mul (2:ℝ)).hasDerivWithinAt (s := Ioo 0 t)
  unfold cumulative
  rw [← hI,lintegral_image_eq_lintegral_abs_deriv_mul (f' := fun _ => 2) measurableSet_Ioo hf
    (fun _ _ _ _ h => mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) h),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact setLIntegral_mono' measurableSet_Ioo (fun x hx => arcSing_double hv ν hx.1)

end P23081.V3

