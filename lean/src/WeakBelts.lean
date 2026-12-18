import KernelPrice
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {F : Phase d → ℝ} {H : LandField d} {γ Γ : ℝ}

theorem weak_belts (hd : 2 ≤ d) (hm : Measurable F) (hf : LocallyIntegrable F)
    (h : LandRep F H) (hg : γ ∈ Icc 0 Γ) :
    BeltBound γ 2 F (area d * 4 * (ENNReal.ofReal (2^Γ) * landCost γ H)) := by
  haveI : NeZero d := ⟨by omega⟩
  let s := fun n : ℕ => 1 / ((n:ℝ)+1)
  have hs (n : ℕ) : 0 < s n := by unfold s; positivity
  have hz : Tendsto s atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let g := fun n => trim (4*s n) (regularize (hs n) F)
  have hgm (n) : Measurable (g n) :=
    trim_meas (regular_smooth (hs n) hf).continuous.measurable _
  have ht : ∀ᵐ p, Tendsto (fun n => g n p) atTop (𝓝 (F p)) := by
    filter_upwards [kernel_approx hs hz hf,off_diag] with p hp h'
    have hu := hz.const_mul 4
    rw [mul_zero] at hu
    apply hp.congr'
    filter_upwards [hu.eventually (gt_mem_nhds h')] with n hn
    exact (indicator_of_mem (show p ∈ beyond d (4*s n) from hn) _).symm
  apply belt_limit hd hm hgm ht
  intro n S hS
  exact (smooth_belts hd (regular_smooth (hs n) hf) (4*s n) γ S hS).trans
    (mul_le_mul_of_nonneg_left (regular_estimate (hs n) hf h hg) (zero_le _))

lemma Gas.pair_local {H₀ : ℝ} {f : Density d} (hf : Gas H₀ f) :
    LocallyIntegrable (rootPair f) :=
  (hf.root_sq.tensor hf.root_sq).mem.locallyIntegrable (by norm_num)

end P23081.V3

