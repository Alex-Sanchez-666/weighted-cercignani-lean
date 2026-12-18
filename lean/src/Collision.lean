import Main
open MeasureTheory Real Set Filter Topology
namespace P23081

def bounded (x : ℝ) := 1/2 ≤ x ∧ x ≤ 3/2
noncomputable def diss (A B : ℝ) := (B-A)*log (B/A)/4

theorem oneSide {A B : ℝ} (ha : 1/4 ≤ A) (hb : A ≤ B) :
    0 ≤ diss A B ∧ diss A B ≤ (B-A)^2 := by
  have hp : 0 < A := by linarith
  have hr : 1 ≤ B/A := (one_le_div hp).2 hb
  have hl := log_le_sub_one_of_pos (by linarith : 0 < B/A)
  have he : B/A - 1 ≤ 4*(B-A) := by
    rw [div_sub_one hp.ne',div_le_iff₀ hp]
    nlinarith
  unfold diss
  constructor
  · exact div_nonneg (mul_nonneg (sub_nonneg.mpr hb) (log_nonneg hr)) (by norm_num)
  · nlinarith [mul_le_mul_of_nonneg_left (hl.trans he) (sub_nonneg.mpr hb)]

theorem dissBound {A B : ℝ} (ha : 1/4 ≤ A) (hb : 1/4 ≤ B) :
    0 ≤ diss A B ∧ diss A B ≤ (B-A)^2 := by
  rcases le_total A B with h|h
  · exact oneSide ha h
  have he : diss A B = diss B A := by
    unfold diss
    rw [← inv_div B A,log_inv]
    ring
  rw [he,sub_sq_comm]
  exact oneSide hb h

theorem productBound {a b c d t : ℝ}
    (ha : bounded a) (hb : bounded b) (hc : bounded c) (hd : bounded d)
    (h₁ : |c-a| ≤ t/2) (h₂ : |d-b| ≤ t/2) :
    0 ≤ diss (a*b) (c*d) ∧ diss (a*b) (c*d) ≤ 9/4*t^2 := by
  have aux {u v : ℝ} (hu : bounded u) (hv : bounded v) : 1/4 ≤ u*v := by
    nlinarith [hu.1,hv.1]
  obtain ⟨hn,hq⟩ := dissBound (aux ha hb) (aux hc hd)
  refine ⟨hn,hq.trans ?_⟩
  have ht : 0 ≤ t/2 := (abs_nonneg _).trans h₁
  have he : |c*d-a*b| ≤ 3/2*t := by
    rw [show c*d-a*b = (c-a)*d + a*(d-b) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg (by linarith [hd.1] : 0 ≤ d),
      abs_of_nonneg (by linarith [ha.1] : 0 ≤ a)]
    nlinarith [mul_le_mul h₁ hd.2 (by linarith [hd.1]) ht,
      mul_le_mul ha.2 h₂ (abs_nonneg _) (by norm_num)]
  nlinarith [sq_abs (c*d-a*b),abs_nonneg (c*d-a*b)]

variable {Ω : Type} [MeasurableSpace Ω]
noncomputable def production (ν : Measure Ω) (a b c d : Ω → ℝ) :=
  ∫ z, diss (a z * b z) (c z * d z) ∂ν

theorem estimate (ν : Measure Ω) (a b c d r : Ω → ℝ) (ε : ℝ)
    (hi : Integrable (fun z => r z ^ 2) ν)
    (hm : AEStronglyMeasurable (fun z => diss (a z*b z) (c z*d z)) ν)
    (h : ∀ z, bounded (a z) ∧ bounded (b z) ∧ bounded (c z) ∧ bounded (d z) ∧
      |c z-a z| ≤ ε*r z/2 ∧ |d z-b z| ≤ ε*r z/2) :
    0 ≤ production ν a b c d ∧ production ν a b c d ≤
      (9/4*(∫ z, r z^2 ∂ν))*ε^2 := by
  have hs (z : Ω) : 0 ≤ diss (a z*b z) (c z*d z) ∧
      diss (a z*b z) (c z*d z) ≤ (9/4*ε^2)*(r z^2) := by
    obtain ⟨ha,hb,hc,hd,h₁,h₂⟩ := h z
    simpa only [mul_pow,← mul_assoc] using productBound ha hb hc hd h₁ h₂
  have hj := hi.const_mul (9/4*ε^2)
  have hk := hj.mono' hm (Filter.Eventually.of_forall fun z => by
    rw [Real.norm_eq_abs,abs_of_nonneg (hs z).1]
    exact (hs z).2)
  refine ⟨integral_nonneg (fun z => (hs z).1),?_⟩
  have hu := integral_mono hk hj (fun z => (hs z).2)
  rw [integral_const_mul] at hu
  unfold production
  linarith
end P23081
