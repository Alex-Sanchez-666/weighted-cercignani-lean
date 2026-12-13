import Asymptotic
open MeasureTheory Real Filter Set Topology
open scoped ContDiff
namespace P23081

noncomputable def basic (k x : ℝ) : Six :=
  vec 1 ((x-1)^2) (x^(k-2)) 0 (x^k) 0

theorem basicWitness (k : ℝ) (h0 : k ≠ 0) (h2 : k ≠ 2) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ Function.support g ⊆ Ioo (2:ℝ) 3 ∧
      Integrable (fun x => g x • basic k x) μM ∧
      (∫ x, g x • basic k x ∂μM) = vec 0 0 1 0 1 0 := by
  apply smoothRange μM (basic k)
  · intro x hx
    rw [contDiffAt_pi]
    have h := contDiffAt_pi.mp (regular k x hx)
    intro i
    fin_cases i
    · exact h 0
    · exact h 1
    · exact h 2
    · exact contDiffAt_const (c := (0:ℝ))
    · exact h 4
    · exact contDiffAt_const (c := (0:ℝ))
  intro m hm
  obtain ⟨A,B,C,D,E,F,h⟩ := decompose m
  have hr : Relation 2 3 k A B C 0 E 0 := by
    intro x hx
    have he := hm x hx
    rw [basic,h] at he
    linear_combination he
  obtain ⟨hc,he⟩ := physical (by norm_num) (by norm_num) hr h0 h2
  rw [h]
  simp [hc,he]

def FirstOrder (g : ℝ → ℝ) (q c : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ e in 𝓝 (0:ℝ), c*e ≤ entropy3 g q e ∧
    entropy3 g q e ≤ c*e+C*e^2

theorem firstOrder {g : ℝ → ℝ} (hg : Continuous g) (hs : Function.support g ⊆ Ioo (2:ℝ) 3)
    {q c : ℝ} (hm : (∫ x, g x*x^q ∂μM) = c) : FirstOrder g q c := by
  have hc : HasCompactSupport g := by
    apply HasCompactSupport.intro (isCompact_Icc (a := (2:ℝ)) (b := 3))
    intro x hx
    by_contra h
    exact hx (Ioo_subset_Icc_self (hs h))
  obtain ⟨H,hH⟩ := hc.exists_bound_of_continuous hg
  have ht : Tendsto (fun e : ℝ => |e| * H) (𝓝 0) (𝓝 0) := by
    simpa using (continuousAt_id (x := (0:ℝ))).abs.tendsto.mul_const H
  let C := ∫ x, x^q * g x ^ 2 ∂μM
  refine ⟨|C|,abs_nonneg _,?_⟩
  filter_upwards [ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))] with e he
  have ha (x : ℝ) : 0 < 1+e*g x := by
    have hh := hH x
    rw [Real.norm_eq_abs] at hh
    have h : |e*g x| < 1 := by rw [abs_mul]; exact (mul_le_mul_of_nonneg_left hh (abs_nonneg _)).trans_lt he
    linarith [(abs_lt.mp h).1]
  have hu := weighted μM g hg hs q e ha
  simp_rw [mul_comm (g _) _] at hm
  rw [hm,mul_comm e c] at hu
  rw [entropy_polar g hs]
  refine ⟨hu.1,hu.2.trans ?_⟩
  change c*e+e^2*C ≤ _
  linarith [mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg e)]

theorem selectOrders {k a b : ℝ} {g : ℝ → ℝ} (hg : Continuous g)
    (hs : Function.support g ⊆ Ioo (2:ℝ) 3) (w : ℝ → Six)
    (hw : ∀ x, w x 2 = x^(k-2) ∧ w x 4 = x^k)
    (hi : Integrable (fun x => g x • w x) μM)
    (hm : (∫ x, g x • w x ∂μM) = vec 0 0 a 0 b 0) :
    FirstOrder g (k-2) a ∧ FirstOrder g k b := by
  have hh (i : Fin 6) := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℝ) i).integral_comp_comm hi
  have ha := hh 2
  have hb := hh 4
  rw [hm] at ha hb
  change (∫ x, g x * w x 2 ∂μM) = a at ha
  change (∫ x, g x * w x 4 ∂μM) = b at hb
  simp_rw [fun x => (hw x).1] at ha
  simp_rw [fun x => (hw x).2] at hb
  exact ⟨firstOrder hg hs ha,firstOrder hg hs hb⟩
end P23081
