import Entropy
open MeasureTheory Set Filter Topology
open scoped ContDiff
namespace P23081

theorem ratio (D W : ℝ → ℝ) (C : ℝ)
    (hD : ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 ≤ D ε ∧ D ε ≤ C*ε^2)
    (hW : ∀ᶠ ε in 𝓝[>] (0:ℝ), ε ≤ W ε) :
    Tendsto (fun ε => D ε / W ε) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have ht : Tendsto (fun ε : ℝ => C*ε) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using ((continuousAt_id (x := (0:ℝ))).tendsto.const_mul C).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · filter_upwards [hD,hW,self_mem_nhdsWithin] with ε hd hw hp
    exact div_nonneg hd.1 (le_trans (le_of_lt hp) hw)
  · filter_upwards [hD,hW,self_mem_nhdsWithin] with ε hd hw hp
    have he : 0 < ε := hp
    have hc : 0 ≤ C*ε := nonneg_of_mul_nonneg_left (by nlinarith [hd.1,hd.2]) he
    exact (div_le_iff₀ (he.trans_le hw)).mpr (by nlinarith [mul_le_mul_of_nonneg_left hw hc, hd.2])

theorem small (g : ℝ → ℝ) (hg : Continuous g) (hs : Function.support g ⊆ Ioo (2:ℝ) 3) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ x, 1/2 ≤ 1+ε*g x ∧ 1+ε*g x ≤ 3/2 := by
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (2:ℝ) 3) hg.continuousOn
  have ht : Tendsto (fun ε : ℝ => ε*B) (𝓝 (0:ℝ)) (𝓝 0) := by
    simpa using (continuousAt_id (x := (0:ℝ))).tendsto.mul_const B
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))), self_mem_nhdsWithin] with ε hε hp
  intro x
  by_cases hx : g x = 0
  · norm_num [hx]
  have hb := hB x (Ioo_subset_Icc_self (hs hx))
  rw [Real.norm_eq_abs,abs_le] at hb
  have he : 0 < ε := hp
  change ε*B < 1/2 at hε
  constructor <;> nlinarith [hb.1,hb.2]

theorem simultaneous (μ : Measure ℝ) [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (k : ℝ) (h0 : k ≠ 0) (h1 : k ≠ 1) (h2 : k ≠ 2) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ Function.support g ⊆ Ioo (2:ℝ) 3 ∧
      (∫ x, g x • v k x ∂μ) = vec 0 0 1 0 (c₄ k) 0 ∧
      (∀ᶠ ε in 𝓝[>] (0:ℝ), ε ≤ W μ g (k-2) ε ∧ ε ≤ W μ g k ε) ∧
      ∀ D : ℝ → ℝ, ∀ C : ℝ, (∀ᶠ ε in 𝓝[>] (0:ℝ), 0 ≤ D ε ∧ D ε ≤ C*ε^2) →
        ∀ q ∈ ({k-2,k} : Set ℝ), Tendsto (fun ε => D ε / W μ g q ε) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  obtain ⟨g,hg,hs,hi,hm⟩ := witness μ k
  simp only [c₃,if_neg h1,if_neg h2] at hm
  have hh (i : Fin 6) := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℝ) i).integral_comp_comm hi
  have ha := hh 2
  have hb := hh 4
  rw [hm] at ha hb
  change (∫ x, g x * x^(k-2) ∂μ) = 1 at ha
  change (∫ x, g x * x^k ∂μ) = c₄ k at hb
  have hw : ∀ᶠ ε in 𝓝[>] (0:ℝ), ε ≤ W μ g (k-2) ε ∧ ε ≤ W μ g k ε := by
    filter_upwards [small g hg.continuous hs,self_mem_nhdsWithin] with ε he hp
    have hp' : 0 < ε := hp
    have ht (q : ℝ) := (weighted μ g hg.continuous hs q ε
      (fun x => by linarith [(he x).1])).1
    have hl := ht (k-2)
    have hr := ht k
    simp_rw [mul_comm (g _) _] at ha hb
    rw [ha,mul_one] at hl
    rw [hb,c₄,if_neg h0] at hr
    exact ⟨hl,by split at hr <;> linarith⟩
  refine ⟨g,hg,hs,hm,hw,?_⟩
  intro D C hd q hq
  rcases hq with rfl|hq
  · exact ratio D _ C hd (hw.mono fun _ h => h.1)
  · rw [mem_singleton_iff] at hq
    subst q
    exact ratio D _ C hd (hw.mono fun _ h => h.2)
end P23081
