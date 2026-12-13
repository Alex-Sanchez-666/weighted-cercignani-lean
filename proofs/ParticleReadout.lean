import MeanSquare
open MeasureTheory Set Real
namespace P23081

noncomputable def offDiag {n : ℕ} (a : Fin n → ℝ) :=
  ∑ i, ∑ j ∈ Finset.univ.erase i, a i * a j

theorem orderedPairs {n : ℕ} (a : Fin n → ℝ) :
    (∑ i, a i)^2 = (∑ i, a i^2) + offDiag a := by
  rw [sq,Finset.sum_mul,offDiag,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum,sq]
  exact (Finset.add_sum_erase _ (fun j => a i * a j) (Finset.mem_univ i)).symm

variable {X : Type*} [MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P]
  {N : X → ℕ} (a : ∀ x, Fin (N x) → ℝ)

noncomputable def readout (d : ℝ) (x : X) := d^2 * ∑ i, a x i

omit [MeasurableSpace X] in
theorem readoutSquare (d : ℝ) (x : X) :
    readout a d x ^ 2 = d^2 * readout (fun y i => a y i ^ 2) d x + d^4 * offDiag (a x) := by
  unfold readout
  rw [mul_pow,orderedPairs]
  ring

theorem particleMSE {d m η D : ℝ}
    (hd : d^2 ≤ η) (hm : |m| ≤ 1)
    (hi : Integrable (readout a d) P)
    (hj : Integrable (readout (fun y i => a y i ^ 2) d) P)
    (hk : Integrable (fun x => d^4 * offDiag (a x)) P)
    (hb : (∫ x, readout (fun y i => a y i ^ 2) d x ∂P) ≤ 3)
    (h₁ : |(∫ x, readout a d x ∂P)-m| ≤ 2*η)
    (h₂ : |(∫ x, d^4 * offDiag (a x) ∂P)-m^2| ≤ 2*η+D) :
    (∫ x, (readout a d x-m)^2 ∂P) ≤ 9*η+D := by
  have hs : Integrable (fun x => readout a d x ^ 2) P := by
    simp_rw [readoutSquare]
    exact (hj.const_mul _).add hk
  apply mseMoments hi hs (sq_nonneg d) hd hb hm _ h₁ h₂
  simp_rw [readoutSquare]
  rw [integral_add (hj.const_mul _) hk, integral_const_mul]

theorem countMSE {d η D : ℝ} (hd : d^2 ≤ η) (hη : η ≤ 1)
    (hi : Integrable (fun x => d^2 * (N x : ℝ)) P)
    (hk : Integrable (fun x => d^4 * ((N x : ℝ)^2 - (N x : ℝ))) P)
    (h₁ : |(∫ x, d^2 * (N x : ℝ) ∂P)-1| ≤ 2*η)
    (h₂ : |(∫ x, d^4 * ((N x : ℝ)^2 - (N x : ℝ)) ∂P)-1| ≤ 2*η+D) :
    (∫ x, (d^2 * (N x : ℝ)-1)^2 ∂P) ≤ 9*η+D := by
  let b := fun (x : X) (_ : Fin (N x)) => (1:ℝ)
  have he (x : X) : offDiag (b x) = (N x : ℝ)^2 - (N x : ℝ) := by
    have h := orderedPairs (b x)
    simp only [b,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at h
    exact eq_sub_of_add_eq' h.symm
  have hr : readout b d = (fun x => d^2 * (N x : ℝ)) := by
    ext x
    simp [readout,b]
  have hb : readout (fun y i => b y i ^ 2) d = readout b d := by simp [b]
  have hrr (x : X) : d^2 * (N x : ℝ) = readout b d x := congrFun hr.symm x
  simp_rw [hrr]
  apply particleMSE b hd (by norm_num : |(1:ℝ)| ≤ 1)
  · rwa [hr]
  · rwa [hb,hr]
  · simp_rw [he]; exact hk
  · rw [hb,hr]; linarith [(abs_le.mp h₁).2]
  · rwa [hr]
  · simp_rw [he,one_pow]; exact h₂
end P23081
