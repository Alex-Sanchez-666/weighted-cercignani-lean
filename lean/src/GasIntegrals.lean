import PathTail
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

theorem gaussian_moment [NeZero d] {p t : ℝ} (hp : -(d:ℝ) < p) (ht : 0 < t) :
    Integrable (fun v : Vel d => ‖v‖^p * exp (-t*‖v‖^2)) := by
  apply (integrable_fun_norm_addHaar volume
    (f:=fun r => r^p * exp (-t*r^2))).mpr
  have hi := integrableOn_rpow_mul_exp_neg_mul_sq ht (show -1 < ((d:ℝ)-1)+p by linarith)
  apply hi.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have h : (d:ℝ)-1 = ((d-1:ℕ) : ℝ) := by rw [Nat.cast_sub (NeZero.one_le : 1 ≤ d), Nat.cast_one]
  simp only [Vel,finrank_euclideanSpace_fin,smul_eq_mul,h,rpow_add (show 0 < r from hr),
    Real.rpow_natCast,mul_assoc]

theorem gauss_int [NeZero d] {t : ℝ} (ht : 0 < t) :
    Integrable (fun v : Vel d => exp (-t*‖v‖^2)) := by
  simpa using gaussian_moment (d:=d) (p:=0) (neg_lt_zero.mpr (Nat.cast_pos.mpr (NeZero.pos d))) ht

theorem M_moment [NeZero d] {p : ℝ} (hp : -(d:ℝ) < p) :
    Integrable (fun v : Vel d => ‖v‖^p * maxwell v) := by
  convert (gaussian_moment hp (by norm_num : (0:ℝ)<1/2)).const_mul
    ((2*π)^(-(d:ℝ)/2)) using 1
  funext v
  rw [maxwell,show -‖v‖^2/2 = -(1/2)*‖v‖^2 by ring,mul_left_comm]

theorem M_int [NeZero d] : Integrable (maxwell (d:=d)) := by
  simpa using M_moment (d:=d) (p:=0) (neg_lt_zero.mpr (Nat.cast_pos.mpr (NeZero.pos d)))

theorem M_mass (d : ℕ) : ∫ v : Vel d, maxwell v = 1 := by
  simp_rw [maxwell,show ∀ x : ℝ, -x^2 / 2 = -(1/2)*x^2 by intro x; ring]
  rw [integral_const_mul,GaussianFourier.integral_rexp_neg_mul_sq_norm (by norm_num)]
  rw [show Module.finrank ℝ (Vel d) = d by simp [Vel],show π / (1/2) = 2*π by ring,
    ← rpow_add (by positivity),show -(d:ℝ)/2 + d/2 = 0 by ring,rpow_zero]

lemma mm_mass [NeZero d] : (∫⁻ v : Vel d, mm v) = 1 := by
  unfold mm
  rw [← ofReal_integral_eq_lintegral_ofReal M_int
    (Eventually.of_forall fun v => (maxwell_pos v).le),M_mass,ENNReal.ofReal_one]

variable {f : Vel d → ℝ} {H₀ : ℝ}

lemma Gas.massE (h : Gas H₀ f) : (∫⁻ v, dens f v) = 1 := by
  unfold dens
  rw [← ofReal_integral_eq_lintegral_ofReal h.massInt
    (Eventually.of_forall h.pos),h.mass, ENNReal.ofReal_one]

lemma Gas.energyE (h : Gas H₀ f) :
    (∫⁻ v, ENNReal.ofReal (‖v‖^2) * dens f v) = d := by
  have hn : 0 ≤ᶠ[ae volume] (fun v => ‖v‖^2 * f v) :=
    Eventually.of_forall fun v => mul_nonneg (sq_nonneg _) (h.pos v)
  have he := ofReal_integral_eq_lintegral_ofReal h.energyInt hn
  rw [h.energy,ENNReal.ofReal_natCast] at he
  simp_rw [fun v => ENNReal.ofReal_mul (sq_nonneg ‖v‖) (q:=f v)] at he
  exact he.symm

lemma Gas.deviation_bound (h : Gas H₀ f) : (∫⁻ v, devSq f v) ≤ 2 := by
  haveI : NeZero d := ⟨by have := h.dim; omega⟩
  refine (lintegral_mono (devSq_le h.pos)).trans ?_
  rw [lintegral_add_left (dens_meas h.meas),h.massE,mm_mass]
  norm_num

end P23081.V3

