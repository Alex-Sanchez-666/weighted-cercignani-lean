import PeakRatio
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}
variable {P : ℝ → ℝ}

theorem PeakContrast.no_inward (h : PeakContrast d P) (hp : Profile P) (C T : ℝ) :
    ∃ x y, T < x ∧ x ≤ y ∧ C * ((y/x)^d * P y) < P x := by
  obtain ⟨D,hD,hc⟩ := h
  obtain ⟨n,hn,ht⟩ := ((peakR_out.eventually (eventually_gt_atTop T)).and
    ((stretch_out d).eventually (eventually_gt_atTop (D*C)))).exists
  refine ⟨peakR n,peakS d n,hn,(peakS_range d n).1,?_⟩
  have hj := hp.pos _ ((peakR_gt n).le.trans (peakS_range d n).1)
  have hh := (hc n).1
  rw [pow_succ] at hh
  have hi := mul_lt_mul_of_pos_right ht
    (mul_pos (pow_pos (peak_stretch_pos d n) d) hj)
  change C * (peakStretch d n ^ d * _) < _
  apply lt_of_mul_lt_mul_left _ hD.le
  linarith only [hi,hh]

theorem no_inward_both (hd : 2 ≤ d) (C T : ℝ) :
    (∃ x y, T < x ∧ x ≤ y ∧
      C * ((y/x)^d * rawK d (peakB d) 1 y) < rawK d (peakB d) 1 x) ∧
    (∃ x y, T < x ∧ x ≤ y ∧ C * ((y/x)^d * rawQ d (peakB d) (momentCost 1) 1 y) <
      rawQ d (peakB d) (momentCost 1) 1 x) :=
  ⟨(peak_both hd).1.no_inward (peak_profiles hd).2.1 C T,
    (peak_both hd).2.no_inward (peak_profiles hd).2.2 C T⟩
end P23081.V3

