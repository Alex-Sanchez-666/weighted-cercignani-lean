import WpTailScale
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {ν p γ H₀ D₀ : ℝ} {χ : ℝ → ℝ}

theorem Window.wp_energy (h : Window d ν p χ) (hg : -(d:ℝ) < γ)
    (h₀ : 0 < H₀) (hd : 0 < D₀) :
    Comparable (energyCeiling d (coupled γ (windowB d ν p χ)) H₀ D₀)
      (remaining (windowWeight γ ν p)) := by
  obtain ⟨hA,hK⟩ := h.profiles γ
  have hs := h.floor.law.shell h.second hg hA hK h₀ hd
  apply hs.1.chain
  refine tail_comparison (h.eval_weight γ) ?_ (wp_weight_pos γ ν p) ?_
  swap
  · rcases le_or_gt (wpCritical ν p) γ with hγ|hγ
    · exact Or.inl (wp_weight_mono hγ)
    have hi := (scale_quotient (h.kinetic γ)).2 (wpCritical ν p-γ) (by linarith)
    rw [show γ+2-wpCritical ν p-2+(wpCritical ν p-γ)=0 by ring] at hi
    exact Or.inr ((h.eval_weight γ).2.trans hi)
  filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
  exact div_nonneg (hK.pos _ hx).le (sq_nonneg _)

theorem Window.high_speed (h : Window d ν p χ) (γ : ℝ) {θ : ℝ} (ht : θ ∈ front) :
    Tendsto (fun r : ℝ => coupled γ (windowB d ν p χ) r θ / r^γ) atTop (𝓝 1) := by
  apply tendsto_const_nhds.congr'
  have hv := ht.1
  filter_upwards [eventually_gt_atTop (0:ℝ),
    (tendsto_rpow_atTop h.narrow).eventually (eventually_ge_atTop (1/θ))] with r hr hs
  have hp : 1 ≤ (1+r)^p*θ := (div_le_iff₀ hv).mp (hs.trans
    (Real.rpow_le_rpow hr.le (le_add_of_nonneg_left zero_le_one) h.narrow.le))
  rw [coupled,product,if_pos ht.2,windowB,h.stop _ hp,mul_zero,add_zero,mul_one,
    div_self (by positivity)]

theorem Window.grazing (h : Window d ν p χ) (γ : ℝ) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun θ : ℝ => θ^((d:ℝ)-1+ν) * coupled γ (windowB d ν p χ) r θ / r^γ)
      (𝓝[>] 0) (𝓝 1) := by
  let z := (d:ℝ)-1+ν
  have hd : (2:ℝ) ≤ d := by exact_mod_cast h.dim
  have hz : 0 < z := by unfold z; linarith [h.index]
  have hc : Continuous (fun θ : ℝ => θ^z) :=
    continuous_id.rpow_const (fun _ => Or.inr hz.le)
  have hi : Tendsto (fun θ : ℝ => θ^z+1) (𝓝[>] 0) (𝓝 1) := by
    simpa only [Real.zero_rpow hz.ne',zero_add] using
      ((hc.tendsto 0).add (tendsto_const_nhds (x:=(1:ℝ)))).mono_left
        (nhdsWithin_le_nhds (s:=Ioi 0))
  apply hi.congr'
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by positivity : (0:ℝ) < π/2)),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds
      (by positivity : (0:ℝ) < 1/2/(1+r)^p))] with θ ht hx hy
  have hp : 0 < θ := ht
  have hh : (1+r)^p*θ ≤ 1/2 := by rw [mul_comm]; exact (le_div_iff₀ (by positivity)).mp hy.le
  rw [coupled,product,if_pos hx.le,windowB,h.start _ (by positivity) hh,mul_one,
    show -((d:ℝ)-1)-ν = -z by unfold z;ring,Real.rpow_neg hp.le]
  change θ^z+1 = θ^z*(r^γ*(1+(θ^z)⁻¹))/r^γ
  field_simp

end P23081.V3

