import BeltFraction
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {G : ℝ → ℝ≥0∞} {ν δ t : ℝ}
lemma cumulative_pow (hv : ∀ x, G (2*x) ≤ 4 * G x) (ν δ : ℝ) (n : ℕ) :
    cumulative G ν (2^n*δ) ≤ ENNReal.ofReal (((2:ℝ)^n)^(2-ν)) * cumulative G ν δ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',mul_assoc,Real.mul_rpow (by norm_num) (by positivity),
      ENNReal.ofReal_mul (by positivity),mul_assoc]
    exact (cumulative_double hv _ _).trans (mul_le_mul_of_nonneg_left ih (zero_le _))

lemma cumulative_short (hv : ∀ x, G (2*x) ≤ 4 * G x) (hn : ν < 2)
    (hd : δ ∈ Ioc 0 1) (ht : t ≤ 1/2) :
    cumulative G ν t ≤ ENNReal.ofReal (δ^(ν-2))*cumulative G ν δ := by
  have hp := hd.1
  obtain ⟨n,h₁,h₂⟩ := exists_nat_pow_near (one_le_inv₀ hp |>.mpr hd.2)
    (by norm_num : (1:ℝ)<2)
  have he : t ≤ 2^n*δ := by
    rw [pow_succ,inv_lt_iff_one_lt_mul₀ hp] at h₂
    linarith
  refine ((cumulative_mono G ν he).trans (cumulative_pow hv ν δ n)).trans ?_
  apply mul_le_mul_of_nonneg_right _ (zero_le _)
  apply ENNReal.ofReal_le_ofReal
  rw [show ν-2=-(2-ν) by ring,Real.rpow_neg hp.le,← Real.inv_rpow hp.le]
  exact Real.rpow_le_rpow (by positivity) h₁ (by linarith)

theorem annular_uniform (hv : ∀ x, G (2*x) ≤ 4 * G x) (hn : ν < 2)
    (hd : δ ∈ Ioc 0 1) (ht : t ∈ Ioc 0 (1/4)) :
    annular G ν t ≤ ENNReal.ofReal ((2-ν)*δ^(ν-2)) * cumulative G ν δ := by
  rw [ENNReal.ofReal_mul (sub_nonneg.mpr hn.le),mul_assoc]
  exact (annular_le hv hn ht.1).trans (mul_le_mul_of_nonneg_left
    (cumulative_short hv hn hd (by linarith [ht.2])) (zero_le _))

end P23081.V3

