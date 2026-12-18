import GasIntegrals
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

def bath (d : ℕ) : ℝ := 2*√(d:ℝ)
theorem bath_ge (hd : 2 ≤ d) : 1 ≤ bath d := by
  have h : (2:ℝ) ≤ (d:ℝ) := by exact_mod_cast hd
  unfold bath
  nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) d),Real.sqrt_nonneg (d:ℝ)]

variable {f : Vel d → ℝ} {H₀ : ℝ}

lemma Gas.chebyshev (h : Gas H₀ f) {x : ℝ} (hx : 0 < x) :
    (∫⁻ v, tailFn x (dens f) v) ≤ ENNReal.ofReal ((d:ℝ)/x^2) := by
  rw [ENNReal.ofReal_div_of_pos (by positivity),ENNReal.ofReal_natCast,
    ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr (by positivity)).ne')
      (Or.inl ENNReal.ofReal_ne_top)]
  rw [mul_comm,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,← h.energyE]
  apply lintegral_mono; intro v
  by_cases hp : x < ‖v‖
  · simp only [tailFn,indicator_of_mem (show v ∈ {u | x < ‖u‖} from hp)]
    exact mul_le_mul_of_nonneg_right
      (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hx.le hp.le 2)) (zero_le _)
  · simp [tailFn,hp]

lemma Gas.mass_parts (h : Gas H₀ f) (D : ℝ) :
    slowMass f D + (∫⁻ v, tailFn D (dens f) v) = 1 := by
  rw [slowMass,coreFn,tailFn,lintegral_indicator (coreMeasSet D),
    lintegral_indicator (tailMeasSet D), ← h.massE,← lintegral_add_compl (μ:=volume) (dens f) (coreMeasSet D)]
  simp only [compl_setOf,not_le]

lemma Gas.bath_mass (h : Gas H₀ f) : ENNReal.ofReal (3/4) ≤ slowMass f (bath d) := by
  have hp : 0 < (d:ℝ) := Nat.cast_pos.mpr (by have := h.dim; omega)
  have he : (d:ℝ)/(bath d)^2 = 1/4 := by
    rw [bath,mul_pow,sq_sqrt hp.le]
    field_simp
    ring
  have hh := h.chebyshev (show 0 < bath d from zero_lt_one.trans_le (bath_ge h.dim))
  rw [he] at hh
  apply (ENNReal.add_le_add_iff_right (ENNReal.ofReal_ne_top (r:=1/4))).mp
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
    show (3:ℝ)/4 + 1/4 = 1 by norm_num, ENNReal.ofReal_one]
  exact (h.mass_parts (bath d)).symm.le.trans (add_le_add le_rfl hh)

def escapeRate (d : ℕ) (L : ℝ) := ENNReal.ofReal ((d:ℝ) / (L/(4*π))^2)

theorem Gas.escape_bound (h : Gas H₀ f) {L : ℝ} (hL : 0 < L) :
    escaped f L ≤ escapeRate d L :=
  h.chebyshev (by positivity)

theorem escape_decay (d : ℕ) : Tendsto (escapeRate d) atTop (𝓝 0) := by
  have h : Tendsto (fun L : ℝ => (L/(4*π))^2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp (tendsto_id.atTop_div_const (by positivity))
  simpa [escapeRate,comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp (h.const_div_atTop (d:ℝ))

end P23081.V3

