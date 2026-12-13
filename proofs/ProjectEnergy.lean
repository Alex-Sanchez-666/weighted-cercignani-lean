import ProjectDistance
open MeasureTheory Real Set Filter Topology
namespace P23081
variable {h : R3 → ℝ} {T e A B d t r c C : ℝ} {f : GasField}

variable {k a b q : ℝ} {g : ℝ → ℝ}

variable {u : R3 → ℝ}

theorem projectEnergy (k : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : R3 → ℝ, Continuous u → HasCompactSupport u →
    ∀ p : Coeff, Projects u p → ∀ q : Coeff,
      energy k (fun x => u x-mode p x) ≤ C*energy k (fun x => u x-mode q x) := by
  obtain ⟨A,hA,ha⟩ := modeEquiv k
  obtain ⟨B,hB,hb⟩ := modeEquiv (-k)
  refine ⟨2*(1+A*B),by positivity,?_⟩
  intro u hu hc p hp q
  have hm := (ha (p-q)).trans (mul_le_mul_of_nonneg_left (projectDistance hu hc hp q k hB hb) hA.le)
  have h1 := residualInt hu hc k q
  have h2 := modeInt k (p-q)
  have hh := integral_mono (residualInt hu hc k p) ((h1.add h2).const_mul 2) (by
    intro x
    simp only [Pi.add_apply]
    have hx : mode p x = mode (p-q) x + mode q x := by rw [← modeSum,sub_add_cancel]
    rw [hx]
    linarith [mul_nonneg (mul_nonneg (Mpos x).le (rpow_pos_of_pos (speed_pos x) k).le)
      (sq_nonneg (u x-mode q x+mode (p-q) x))])
  simp only [Pi.add_def] at hh
  rw [integral_const_mul,integral_add h1 h2] at hh
  unfold energy at hm ⊢
  linarith

theorem bracketResidual (hu : Continuous u) (hc : HasCompactSupport u) (k : ℝ) (p : Coeff) :
    (∫ x, M x * bracket x ^ k * (u x-mode p x)^2) ≤
      (2:ℝ)^|k| * energy k (fun x => u x-mode p x) := by
  have hi := (residualInt hu hc k p).const_mul ((2:ℝ)^|k|)
  have hh (x : R3) : M x * bracket x ^ k * (u x-mode p x)^2 ≤
      (2:ℝ)^|k| * (M x * speed x ^ k * (u x-mode p x)^2) := by
    obtain ⟨hp,hl,ht⟩ := bracketCompare x
    have hx := powerCompare hp (speed_pos x) (by linarith) ht k
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx (Mpos x).le)
      (sq_nonneg _)).trans_eq (by ring)
  unfold energy
  rw [← integral_const_mul]
  apply integral_mono _ hi hh
  apply hi.mono'
  · have hb : Continuous (fun x => bracket x ^ k) := by
      apply Continuous.rpow_const
      · unfold bracket; fun_prop
      exact fun x => Or.inl (bracketCompare x).1.ne'
    have hm : Continuous M := by unfold M gaussian; fun_prop
    exact ((hm.mul hb).mul ((hu.sub (modeCont p)).pow 2)).aestronglyMeasurable
  filter_upwards with x
  have := (bracketCompare x).1
  have := Mpos x
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact hh x
end P23081
