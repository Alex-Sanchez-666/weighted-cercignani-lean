import RadialFailure
open MeasureTheory Real Set Filter Topology
open scoped ContDiff
namespace P23081

noncomputable def bracket (x : R3) := √(1 + ‖x‖^2)

theorem bracketCompare (x : R3) : 0 < bracket x ∧ bracket x ≤ speed x ∧ speed x ≤ 2 * bracket x := by
  unfold bracket speed
  have h := Real.sq_sqrt (show 0 ≤ 1 + ‖x‖^2 by positivity)
  have j := Real.sqrt_nonneg (1+‖x‖^2)
  exact ⟨by positivity,by nlinarith [norm_nonneg x],by nlinarith [sq_nonneg (‖x‖-1)]⟩

theorem powerCompare {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h : x ≤ 2*y) (g : y ≤ 2*x) (k : ℝ) : x ^ k ≤ (2:ℝ)^|k| * y ^ k := by
  rcases le_total 0 k with he|he
  · rw [abs_of_nonneg he,← Real.mul_rpow (by norm_num) hy.le]
    exact Real.rpow_le_rpow hx.le h he
  · rw [abs_of_nonpos he,Real.rpow_neg (by norm_num),← div_eq_inv_mul,
      le_div_iff₀ (by positivity),mul_comm,← Real.mul_rpow (by norm_num) hx.le]
    exact Real.rpow_le_rpow_of_nonpos hy g he

theorem bracketEnergy {g : R3 → ℝ} (hg : Continuous g) (hc : HasCompactSupport g)
    (k : ℝ) (a : Coeff) :
    energy k (fun x => g x - mode a x) ≤ (2:ℝ)^|k| *
      ∫ x, M x * bracket x ^ k * (g x - mode a x)^2 := by
  have h := residualInt hg hc k a
  have hi : Integrable (fun x => M x * bracket x ^ k * (g x - mode a x)^2) := by
    apply (h.const_mul ((2:ℝ)^|k|)).mono'
    · have hb : Continuous (fun x => bracket x ^ k) := by
        apply Continuous.rpow_const
        · unfold bracket; fun_prop
        · exact fun x => Or.inl (bracketCompare x).1.ne'
      have hm : Continuous M := by unfold M gaussian; fun_prop
      have ha : Continuous (mode a) := by unfold mode; fun_prop
      exact ((hm.mul hb).mul ((hg.sub ha).pow 2)).aestronglyMeasurable
    filter_upwards with x
    obtain ⟨hp,hl,hu⟩ := bracketCompare x
    have hm := Mpos x
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    have ht := powerCompare hp (speed_pos x) (by linarith) hu k
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht hm.le)
      (sq_nonneg _)).trans_eq (by ring)
  rw [← integral_const_mul]
  apply integral_mono h (hi.const_mul _)
  intro x
  dsimp only
  obtain ⟨hp,hl,hu⟩ := bracketCompare x
  have ht := powerCompare (speed_pos x) hp hu (by linarith) k
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht (Mpos x).le)
    (sq_nonneg _)).trans_eq (by ring)

theorem spectralOfBracket {K : Kernel} {k c : ℝ} (hc : 0 < c)
    (hs : ∀ g : R3 → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → ∃ a : Coeff,
      c * (∫ x, M x * bracket x ^ k * (g x - mode a x)^2) ≤ quadraticForm K g) :
    Spectral K k := by
  refine ⟨c / (2:ℝ)^|k|,by positivity,?_⟩
  intro g hg ht
  obtain ⟨a,ha⟩ := hs g hg ht
  refine ⟨a,le_trans (mul_le_mul_of_nonneg_left (bracketEnergy hg.continuous ht k a)
    (by positivity : 0 ≤ c / (2:ℝ)^|k|)) ?_⟩
  rw [← mul_assoc,div_mul_cancel₀ _ (by positivity)]
  exact ha
end P23081
