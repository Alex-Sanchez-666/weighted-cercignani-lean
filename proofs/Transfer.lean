import Projection
open MeasureTheory Real Filter Set Topology
open scoped ContDiff
namespace P23081

theorem projectionBound {m L : ℝ} (hm : 0 < m) (k : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ p, RatioClass m L p → Physical p →
      ∀ a, energy k (log ∘ p) ≤ B * energy k (fun x => log (p x)-mode a x) := by
  obtain ⟨C,hc,he⟩ := modeEquiv (-k)
  obtain ⟨F,hf,hu⟩ := modeEquiv k
  let A := C/m
  have ha : 0 < A := div_pos hc hm
  refine ⟨2 + 2*F*(L^2*A^2/C), by positivity,?_⟩
  intro p h hh a
  let r := fun x => log (p x)-mode a x
  have ht : energy 0 (mode a) ≤ L^2*A^2/C * energy k r := by
    have h₁ := projectionIntegral h hh k ha.le a
    rw [show 2*m*A = 2*C by unfold A; field_simp] at h₁
    rw [div_mul_eq_mul_div,le_div_iff₀ hc]
    unfold r
    linarith [he a]
  have hi := residualInt h.logSmooth.continuous h.logCompact k a
  have hj := modeInt k a
  have hs : energy k (log ∘ p) ≤ 2*(energy k r+energy k (mode a)) := by
    unfold energy r
    simp only [Function.comp_apply] at hi
    rw [← integral_add hi hj,← integral_const_mul]
    apply integral_mono (energyIntCompact h.logSmooth.continuous h.logCompact _) ((hi.add hj).const_mul 2)
    intro x
    simp only [Pi.add_apply,Function.comp_apply]
    have hn := mul_pos (Mpos x) (rpow_pos_of_pos (speed_pos x) k)
    linarith [mul_nonneg hn.le (sq_nonneg (log (p x)-2*mode a x))]
  change _ ≤ _ * energy k r
  linarith [hu a,mul_le_mul_of_nonneg_left ht hf.le]

theorem phiBounds {m L t : ℝ} (hm : 0 < m) (hm' : m < 1) (hL : 1 < L)
    (ht : t ∈ Icc m L) : 0 ≤ Phi t ∧ Phi t ≤ L^2 * log t ^ 2 := by
  have ht' := hm.trans_le ht.1
  have hu := sandwich (s := t-1) (by linarith)
  rw [cost,add_sub_cancel] at hu
  obtain ⟨c,hc,he⟩ := secant hm (show (1:ℝ) ∈ Icc m L from ⟨hm'.le,hL.le⟩) ht
  rw [log_one,sub_zero] at he
  unfold Phi
  constructor
  · linarith [hu.1]
  have hh : (t-1)^2 ≤ L^2*log t^2 := by
    rw [he,mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hm.le.trans hc.1) hc.2 2) (sq_nonneg _)
  linarith [hu.2]

theorem entropyUpper {m L : ℝ} {p : R3 → ℝ} (h : RatioClass m L p) {q k : ℝ} (hq : q ≤ k) :
    E q p ≤ L^2 * energy k (log ∘ p) := by
  have hi := (energyIntCompact h.logSmooth.continuous h.logCompact k).const_mul (L^2)
  have hb (x : R3) : 0 ≤ M x * speed x^q * Phi (p x) ∧
      M x * speed x^q * Phi (p x) ≤ L^2*(M x*speed x^k * (log ∘ p) x ^ 2) := by
    obtain ⟨hn,hu⟩ := phiBounds h.lower h.low h.high (h.bounds x)
    have hm := Mpos x
    have hs := speed_pos x
    refine ⟨by positivity,?_⟩
    apply (mul_le_mul (mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_exponent_le (speed_one x) hq) hm.le) hu hn (by positivity)).trans
    simp only [Function.comp_apply]
    exact le_of_eq (by ring)
  have hj : Integrable (fun x => M x * speed x^q * Phi (p x)) := by
    apply hi.mono'
    · have hp := h.smooth.continuous.measurable
      unfold Phi M gaussian speed; fun_prop
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg (hb x).1]
    exact (hb x).2
  unfold E energy
  rw [← integral_const_mul]
  exact integral_mono hj hi (fun x => (hb x).2)

/-- The precise linear input needed for the nonlinear implication.
An arbitrary approximating invariant suffices. -/
def Spectral (K : Kernel) (k : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ g : R3 → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
    ∃ a : Coeff, c * energy k (fun x => g x-mode a x) ≤ quadraticForm K g

theorem nonlinearLower {K : Kernel} {q k m L : ℝ} (hK : Spectral K k)
    (hq : q ≤ k) (hm : 0 < m) (hL : 1 < L) :
    ∃ c : ℝ, 0 < c ∧ ∀ p, RatioClass m L p → Physical p →
      c * E q p ≤ D K (fun x => M x * p x) := by
  obtain ⟨d,hd,hlin⟩ := hK
  obtain ⟨B,hb,hproj⟩ := projectionBound (L := L) hm k
  have hl : 0 < L := by linarith
  refine ⟨m^2*d/(L^2*B),by positivity,?_⟩
  intro p hp hphys
  obtain ⟨a,ha⟩ := hlin _ hp.logSmooth hp.logCompact
  have ht := (entropyUpper hp hq).trans (mul_le_mul_of_nonneg_left (hproj p hp hphys a) (sq_nonneg L))
  apply le_trans (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ m^2*d/(L^2*B)))
  apply le_trans _ (nonlinearComparison K hp).1
  apply le_trans _ (mul_le_mul_of_nonneg_left ha (sq_nonneg m))
  simp only [Function.comp_apply]
  exact le_of_eq (by field_simp)
end P23081
