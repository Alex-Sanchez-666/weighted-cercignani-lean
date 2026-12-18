import EntropyControl
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

def root (f : Vel d → ℝ) (v : Vel d) := √(f v)
variable {H₀ : ℝ} {f : Vel d → ℝ}

@[fun_prop] theorem root_meas (hf : Measurable f) : Measurable (root f) :=
  hf.sqrt

lemma root_pos (f : Vel d → ℝ) (v : Vel d) : 0 ≤ root f v := sqrt_nonneg _

lemma Gas.root_sq (h : Gas H₀ f) : SqInt (root f) := by
  refine ⟨root_meas h.meas,?_⟩
  simp only [root,sq_sqrt (h.pos _)]
  exact h.massInt

lemma Gas.root_mass (h : Gas H₀ f) : mass2 (root f) = 1 := by
  simp only [mass2,root,sq_sqrt (h.pos _),h.mass]

def basePart (f : Vel d → ℝ) (H₀ : ℝ) :=
  coreFn (bath d) (trimmed f (exp (1+4*H₀)))

lemma Gas.base_mass (h : Gas H₀ f) : ENNReal.ofReal (1/2) ≤ ∫⁻ x, basePart f H₀ x := by
  have ht := h.cap
  have hh := h.trim (by positivity : 0 < 4*H₀) {x | ‖x‖ ≤ bath d}
  have he : H₀/(4*H₀) = 1/4 := by field_simp
  rw [he] at hh
  have hm := h.bath_mass
  simp only [slowMass,coreFn,lintegral_indicator (coreMeasSet _)] at hm
  rw [basePart,coreFn,lintegral_indicator (coreMeasSet _)]
  apply (ENNReal.add_le_add_iff_right (ENNReal.ofReal_ne_top (r:=1/4))).mp
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),show (1:ℝ)/2+1/4 = 3/4 by norm_num]
  exact hm.trans hh

lemma base_point (H₀ : ℝ) (f : Vel d → ℝ) (x : Vel d) :
    basePart f H₀ x ≤ ENNReal.ofReal (√(exp (1+4*H₀))) * ENNReal.ofReal (root f x) := by
  have h := indicator_le_self {v | ‖v‖ ≤ bath d} (trimmed f (exp (1+4*H₀))) x
  refine h.trans ?_
  unfold trimmed dens root
  rcases le_total (f x) (exp (1+4*H₀)) with he|he
  · refine (min_le_left _ _).trans ?_
    rw [← ENNReal.ofReal_mul (sqrt_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    rcases le_total (f x) 0 with hh|hh
    · exact hh.trans (by positivity)
    · simpa only [← sq,sq_sqrt hh] using
        mul_le_mul_of_nonneg_right (sqrt_le_sqrt he) (sqrt_nonneg (f x))
  · refine (min_le_right _ _).trans ?_
    rw [← ENNReal.ofReal_mul (sqrt_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    simpa only [← sq,sq_sqrt (exp_pos _).le] using
      mul_le_mul_of_nonneg_left (sqrt_le_sqrt he) (sqrt_nonneg (exp (1+4*H₀)))

end P23081.V3

