import Transfer
open MeasureTheory Real Set Filter Topology
namespace P23081

theorem phiDerivative {x : ℝ} (hx : 0 < x) :
    HasDerivAt Phi (log x) x := by
  have h := (((hasDerivAt_id' x).mul (hasDerivAt_log hx.ne')).sub
    (hasDerivAt_id' x)).add_const (1:ℝ)
  rw [mul_inv_cancel₀ hx.ne',one_mul,add_sub_cancel_right] at h
  exact h

noncomputable def discrepancy (L x : ℝ) := 2*L*Phi x-(x-1)^2

theorem discrepancyDeriv (L : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (discrepancy L) (2*L*log x - 2*(x-1)) x := by
  have h := ((phiDerivative hx).const_mul (2*L)).sub (((hasDerivAt_id' x).sub_const 1).pow 2)
  simpa [discrepancy] using h

theorem discrepancySign {m L x : ℝ} (hm : 0 < m) (hm' : m ≤ 1) (hl : 1 ≤ L)
    (hx : x ∈ Icc m L) (a : ℝ) :
    ∃ y ∈ Icc m L, discrepancy a x = (2*a*log y-2*(y-1))*(x-1) ∧
      0 ≤ (y-1)*(x-1) := by
  have hz : discrepancy a 1 = 0 := by norm_num [discrepancy,Phi]
  have aux {u v : ℝ} (hu : m ≤ u) (hv : u < v) :
      ∃ y ∈ Ioo u v, (2*a*log y-2*(y-1))*(v-u) = discrepancy a v-discrepancy a u := by
    obtain ⟨y,hy,he⟩ := exists_hasDerivAt_eq_slope (discrepancy a)
      (fun z => 2*a*log z-2*(z-1)) hv
      (fun z h => (discrepancyDeriv a (hm.trans_le (hu.trans h.1))).continuousAt.continuousWithinAt)
      (fun z h => discrepancyDeriv a (hm.trans_le (hu.trans h.1.le)))
    exact ⟨y,hy,(eq_div_iff (sub_ne_zero.mpr hv.ne')).mp he⟩
  rcases lt_trichotomy x 1 with h|h|h
  · obtain ⟨y,hy,he⟩ := aux hx.1 h
    exact ⟨y,⟨hx.1.trans hy.1.le,hy.2.le.trans hl⟩,by linarith,
      mul_nonneg_of_nonpos_of_nonpos (by linarith [hy.2]) (by linarith)⟩
  · subst x; exact ⟨1,⟨hm',hl⟩,by simp [hz]⟩
  obtain ⟨y,hy,he⟩ := aux hm' h
  exact ⟨y,⟨hm'.trans hy.1.le,hy.2.le.trans hx.2⟩,by linarith,
    mul_nonneg (by linarith [hy.1]) (by linarith)⟩

theorem phiSharp {m L x : ℝ} (hm : 0 < m) (hm' : m ≤ 1) (hl : 1 ≤ L)
    (hx : x ∈ Icc m L) :
    2*m*Phi x ≤ (x-1)^2 ∧ (x-1)^2 ≤ 2*L*Phi x := by
  have aux (a : ℝ) : ∃ c ∈ Icc m L, ∃ t : ℝ, 0 ≤ t ∧ discrepancy a x = (a-c)*t := by
    obtain ⟨y,hy,he,hp⟩ := discrepancySign hm hm' hl hx a
    obtain ⟨c,hc,h⟩ := secant hm (show (1:ℝ) ∈ Icc m L from ⟨hm',hl⟩) hy
    rw [log_one,sub_zero] at h
    have hn : 0 ≤ log y*(x-1) := by
      rw [h,mul_assoc] at hp
      exact nonneg_of_mul_nonneg_right hp (hm.trans_le hc.1)
    exact ⟨c,hc,2*(log y*(x-1)),by positivity,by rw [he,h]; ring⟩
  obtain ⟨c,hc,t,ht,he⟩ := aux m
  obtain ⟨d,hd,u,hu,hf⟩ := aux L
  unfold discrepancy at he hf
  constructor
  · linarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hc.1) ht]
  · linarith [mul_nonneg (sub_nonneg.mpr hd.2) hu]
end P23081
