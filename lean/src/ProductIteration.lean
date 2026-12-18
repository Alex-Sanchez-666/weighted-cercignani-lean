import SameCorrelation
import Perpendicular
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

def AlmostProduct (c : Vel d → ℝ) (δ : ℝ) :=
  (∀ x, c x ∈ Icc (0:ℝ) 1) ∧
  (∀ x y, ‖x‖ = ‖y‖ → c x ≤ c y + δ) ∧
  (∀ x y, ⟪x,y⟫ = 0 → c (x+y) ≤ c x*c y+δ)

variable {u c : Vel d → ℝ} {δ : ℝ}

lemma SameCorr.product (h : SameCorr (tensor2 u u) (δ^2)) (hd : δ ∈ Icc (0:ℝ) 1)
    (hu : SqInt u) (hp : ∀ x, 0 ≤ u x) (hm : mass2 u = 1) : AlmostProduct (corr u) δ := by
  refine ⟨fun x => ⟨corr_nonneg hp _,(le_abs_self _).trans ((hu.corr_bound x).trans hm.le)⟩,?_,?_⟩
  · intro x y hx
    have hh := (abs_le.mp (h.radial hx)).2
    simp only [corr_tensor,corr_neg] at hh
    nlinarith [hd.1,corr_nonneg hp y]
  · intro x y hx
    have hh := (abs_le.mp (h.perp hx)).2
    simp only [corr_tensor,corr_zero,hm] at hh
    nlinarith [hd.1,hd.2]

lemma AlmostProduct.extend (hd : 2 ≤ d) (h : AlmostProduct c δ) {x y : Vel d}
    (hr : ‖x‖ ≤ ‖y‖) : c y ≤ c x+3*δ := by
  obtain ⟨u,v,hu,hy,ho⟩ := orthogonal_split hd (norm_nonneg x) hr
  linarith [h.2.1 y (u+v) hy.symm,h.2.2 u v ho,h.2.1 u x hu,
    mul_le_of_le_one_right (h.1 u).1 (h.1 v).2]

lemma iter_error {A x y z : ℝ} (hd : 0 ≤ δ) (ha : 1 ≤ A)
    (_hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) (hz : z ∈ Icc (0:ℝ) 1)
    (hx' : x ≤ z+A*δ+δ) (hy' : y ≤ z+A*δ+δ) :
    x*y+δ ≤ z^2+5*A*δ := by
  have he : 0 ≤ A*δ+δ := by nlinarith
  have hu := mul_le_mul_of_nonneg_right hx' hy.1
  have hv := mul_le_mul_of_nonneg_left hy' hz.1
  linarith [mul_le_of_le_one_right he hy.2,mul_le_of_le_one_right he hz.2,
    mul_le_mul_of_nonneg_right ha hd]

theorem AlmostProduct.iterate (hd : 2 ≤ d) (h : AlmostProduct c δ) (hδ : 0 ≤ δ)
    (x : Vel d) (n : ℕ) :
    ∃ y : Vel d, ‖y‖ ≤ 2^n*‖x‖ ∧ c y ≤ (c x)^(2^n)+5^n*δ := by
  induction n with
  | zero => exact ⟨x,by simp,by simpa using le_add_of_nonneg_right (a:=c x) hδ⟩
  | succ n ih =>
    obtain ⟨y,hy,he⟩ := ih
    obtain ⟨u,v,hu,hv,ho⟩ := orthogonal_pair hd (norm_nonneg y) (norm_nonneg y)
    refine ⟨u+v,?_,(h.2.2 u v ho).trans ?_⟩
    · rw [pow_succ]
      linarith [norm_add_le u v]
    rw [pow_succ 2 n,pow_mul,pow_succ' (5:ℝ)]
    exact iter_error hδ (one_le_pow₀ (by norm_num)) (h.1 u) (h.1 v)
      ⟨pow_nonneg (h.1 x).1 _,pow_le_one₀ (h.1 x).1 (h.1 x).2⟩
      (by linarith [h.2.1 u y hu]) (by linarith [h.2.1 v y hv])

end P23081.V3

