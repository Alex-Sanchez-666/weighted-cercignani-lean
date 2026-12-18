import TimeSpeed
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

namespace TimeMesh
variable {a b κ ε : ℝ} {H : ℝ → ℝ}

def Falling (H : ℝ → ℝ) (a b : ℝ) := ∀ᵐ x ∂volume.restrict (Ioc a b),
  HasDerivAt H (deriv H x) x ∧ deriv H x ≤ 0

lemma short_length (h : a < b) (hf : Falling H a b) (hk : 0 < κ) :
    Tendsto (fun n => ENNReal.ofReal (run H a b κ n id)) atTop (𝓝 0) := by
  let F := fun n => grid a b n (mark H a b κ n)
  have h₁ (n) : F n ≤ᶠ[ae (volume.restrict (Ioc a b))] (fun _ => 1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    obtain ⟨i,hi,hx⟩ := cover h n hx
    unfold F
    rw [grid_at h hi hx,mark]
    split_ifs <;> simp
  have h₂ : (∫⁻ _ in Ioc a b, (1:ℝ≥0∞)) ≠ ⊤ := by
    rw [setLIntegral_const,Real.volume_Ioc]; finiteness
  have h₃ : ∀ᵐ x ∂volume.restrict (Ioc a b),
      Tendsto (fun n => F n x) atTop (𝓝 (0:ℝ≥0∞)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc,hf] with x hx hd
    apply tendsto_const_nhds.congr'
    filter_upwards [(speed_limit h hx hd.1).eventually
      (gt_mem_nhds (lt_of_le_of_lt hd.2 hk))] with n hn
    obtain ⟨hi,hu⟩ := pick_ok h hx n
    have hs : speed H a b n (pick h hx n) < κ := hn
    unfold F
    rw [grid_at h hi hu,mark,if_neg (not_lt.mpr hs.le)]
  have hi := tendsto_lintegral_of_dominated_convergence (F:=F) (f:=fun _ => 0)
    (fun _ => 1) (fun _ => grid_meas _ _ _ _) h₁ h₂ h₃
  simpa only [F,mark_int h,lintegral_zero] using hi

lemma ac_run (h : a < b) (hf : Falling H a b) (hc : AbsolutelyContinuousOnInterval H a b)
    (hk : 0 < κ) (he : 0 < ε) :
    ∀ᶠ n in atTop, run H a b κ n H < ε := by
  obtain ⟨δ,hδ,hj⟩ := (absolutelyContinuousOnInterval_iff _ _ _).mp hc ε he
  filter_upwards [(short_length h hf hk).eventually
    (gt_mem_nhds (ENNReal.ofReal_pos.mpr hδ))] with n hn
  apply hj _ (bouts_valid h H κ n)
  exact (ENNReal.ofReal_lt_ofReal_iff hδ).mp hn

end TimeMesh

end P23081.V3

