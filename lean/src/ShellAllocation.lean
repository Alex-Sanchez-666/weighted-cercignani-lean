import EnergySup
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {P Q : ℝ → ℝ} {L F E δ D ε R S k : ℝ}

lemma inexpensive (hP : Profile P) (h : Below P Q)
    (hq : ∀ᶠ s in atTop, 0 ≤ quotientCost Q s) :
    ∃ E : ℝ, 0 < E ∧ ∀ᶠ R in atTop, 0 ≤ lowerTail (quotientCost Q) R ∧
      ∃ S, 2*R ≤ S ∧ P S ≤ E*S^2*(1+lowerTail (quotientCost Q) R) := by
  obtain ⟨C,hC,hc⟩ := hP.comp
  obtain ⟨A,hA,ha⟩ := h
  obtain ⟨r,hr⟩ := eventually_atTop.mp ha
  refine ⟨C*A,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop r,eventually_ge_atTop (1:ℝ),lower_tail_bounds hq]
    with R hR hR' hk
  obtain ⟨s,hs,ht⟩ := hk.2.2
  have hi := hR'.trans hs
  have hx := hc (2*s) s (by linarith) hi le_rfl (by linarith)
  unfold quotientCost at ht
  have hj := (div_le_iff₀ (by nlinarith : 0 < s^2)).mp ht
  refine ⟨hk.1,2*s,by linarith,?_⟩
  apply hx.trans
  apply le_trans (mul_le_mul_of_nonneg_left (hr s (hR.trans hs)) (by linarith))
  rw [← mul_assoc,mul_assoc (C*A)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold quotientCost at hk ⊢
  linarith [sq_nonneg s,mul_nonneg (sq_nonneg s) hk.1]

lemma shell_allocation (hd : 0 < D) (hδ : 0 < δ) (hl : 0 < L) (hf : 0 < F) (he : 0 < E) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {S k X : ℝ}, 1 ≤ S → 0 ≤ k → X ≤ E*S^2*(1+k) →
      ∃ a : ℝ, 0 < a ∧ a*S^2 ≤ δ ∧ a*S^2 = ε*(1/(1+k)) ∧
        L*(a*X) + F*a^2 ≤ D/2 := by
  let ε := min (min δ 1) (D/2/(L*E+F))
  have hp : 0 < ε := by unfold ε; positivity
  have hh : ε*(L*E+F) ≤ D/2 := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hj : ε ≤ min δ 1 := min_le_left _ _
  refine ⟨ε,hp,?_⟩
  intro S k X hs hk hx
  have hS := zero_lt_one.trans_le hs
  let a := ε*(1/(1+k))/S^2
  have ha : 0 < a := by unfold a; positivity
  have hm : a*S^2 = ε*(1/(1+k)) := div_mul_cancel₀ _ (by positivity)
  have h₁ : a*S^2 ≤ ε := by
    rw [hm]
    exact mul_le_of_le_one_right hp.le (div_le_self zero_le_one (by linarith))
  have h₂ := (le_mul_of_one_le_right ha.le (one_le_pow₀ hs)).trans h₁
  have h₃ : a*X ≤ ε*E := by
    apply (mul_le_mul_of_nonneg_left hx ha.le).trans
    rw [show a*(E*S^2*(1+k)) = E*(a*S^2)*(1+k) by ring,hm]
    exact le_of_eq (by field_simp)
  have h₄ : a^2 ≤ ε := (pow_le_of_le_one ha.le (h₂.trans ((le_min_iff.mp hj).2)) (by norm_num : (2:ℕ) ≠ 0)).trans h₂
  exact ⟨a,ha,h₁.trans (le_min_iff.mp hj).1,hm,
    by linarith [mul_le_mul_of_nonneg_left h₃ hl.le,mul_le_mul_of_nonneg_left h₄ hf.le]⟩

end P23081.V3

