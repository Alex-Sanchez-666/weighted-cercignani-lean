import Branches
open MeasureTheory Real Set Topology Filter
open scoped ContDiff
namespace P23081

def Family (k a b : ℝ) (w : ℝ → Six) (g : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ (liftG g) ∧ Function.support (liftG g) ⊆ {x | 1 < ‖x‖ ∧ ‖x‖ < 2} ∧
  (∀ e : ℝ, (∫ u : R3, (density g e u - M u) • w (speed u)) =
      e • vec 0 0 a 0 b 0 ∧ (∫ u : R3, (density g e u - M u) • u) = 0) ∧
  (∀ᶠ e in 𝓝 (0:ℝ), ∀ u, M u/2 ≤ density g e u ∧ density g e u ≤ 3*M u/2) ∧
  FirstOrder g (k-2) a ∧ FirstOrder g k b ∧
  ∀ K : Kernel, 0 < Q (boltzmann K).scatter g ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ e in 𝓝 (0:ℝ),
      |D K (density g e) - e^2 * Q (boltzmann K).scatter g| ≤ C * |e|^3

theorem buildFamily {k a b : ℝ} {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hs : Function.support g ⊆ Ioo (2:ℝ) 3) (w : ℝ → Six)
    (hw : ∀ x, w x 2 = x^(k-2) ∧ w x 4 = x^k)
    (hi : Integrable (fun x => g x • w x) μM)
    (hm : (∫ x, g x • w x ∂μM) = vec 0 0 a 0 b 0)
    (hn : a ≠ 0 ∨ b ≠ 0) : Family k a b w g := by
  obtain ⟨ht,hu⟩ := liftSmooth g hg hs
  obtain ⟨ha,hb⟩ := selectOrders hg.continuous hs w hw hi hm
  have hp (e : ℝ) : (∫ u : R3, (density g e u-M u) • w (speed u)) =
      e • vec 0 0 a 0 b 0 := by
    rw [← hm,← polar (fun x => g x • w x) (by
      intro x hx
      have hz : g x = 0 := by
        by_contra h
        linarith [(hs h).1]
      simp [hz]), ← integral_smul]
    apply integral_congr_ae
    filter_upwards with u
    simp only [density,liftG,← mul_smul]
    congr 1
    ring
  refine ⟨ht,hu,fun e => ⟨hp e,momentum g e⟩,?_,ha,hb,?_⟩
  · have hc : HasCompactSupport g := by
      apply HasCompactSupport.intro (isCompact_Icc (a := (2:ℝ)) (b := 3))
      intro x hx
      by_contra h
      exact hx (Ioo_subset_Icc_self (hs h))
    obtain ⟨H,hH⟩ := hc.exists_bound_of_continuous hg.continuous
    have hlim : Filter.Tendsto (fun e : ℝ => |e| * H) (𝓝 0) (𝓝 0) := by
      simpa using (continuousAt_id (x := (0:ℝ))).abs.tendsto.mul_const H
    filter_upwards [hlim.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))] with e he
    intro u
    have hh : |e*liftG g u| < 1/2 := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left (by simpa [liftG] using hH (speed u)) (abs_nonneg _)).trans_lt he
    obtain ⟨hl,hr⟩ := abs_lt.mp hh
    unfold density
    constructor <;> nlinarith [Mpos u]
  intro K
  apply expansion K hg hs
  intro hz
  have he := hp 1
  simp [density,hz] at he
  rcases hn with h|h
  · exact h (congrFun he.symm 2)
  · exact h (congrFun he.symm 4)

theorem allWeights (k : ℝ) : ∃ g, Family k (c₃ k) (c₄ k) (v k) g := by
  obtain ⟨g,hg,hs,hi,hm⟩ := witness μM k
  refine ⟨g,buildFamily hg hs (v k) (fun _ => ⟨rfl,rfl⟩) hi hm ?_⟩
  by_cases h : k = 2
  · right; subst k; norm_num [c₄]
  · left; simp [c₃,h]; split <;> norm_num

theorem physicalWeights (k : ℝ) (h0 : k ≠ 0) (h2 : k ≠ 2) :
    ∃ g, Family k 1 1 (basic k) g := by
  obtain ⟨g,hg,hs,hi,hm⟩ := basicWitness k h0 h2
  exact ⟨g,buildFamily hg hs (basic k) (fun _ => ⟨rfl,rfl⟩) hi hm (Or.inl one_ne_zero)⟩
end P23081
