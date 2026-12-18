import OrdinaryTests
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

def coldGap (d : ℕ) (t : ℝ) := (d:ℝ) - d/t^2

def spareHeat (d : ℕ) (e t τ : ℝ) := coldGap d t - τ * (e - d/t^2)

def payEntropy (d : ℕ) (t S p : ℝ) :=
  d*log t + S*p + (d - (1-p)*(d/t^2))

variable {t H₀ e c S C b : ℝ}

lemma choose_cold (h : 0 < H₀) (d : ℕ) :
    ∃ t : ℝ, 1 < t ∧ t ≤ 2 ∧ d*log t + coldGap d t < H₀ := by
  have hc : ContinuousAt (fun t : ℝ => d*log t + coldGap d t) 1 := by
    unfold coldGap
    fun_prop (disch:=norm_num)
  have hi := hc.tendsto.eventually (gt_mem_nhds (show
    (fun t : ℝ => d*log t + coldGap d t) 1 < H₀ by simpa [coldGap] using h))
  obtain ⟨t,ht,ht',hx⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 1, 1 < t from self_mem_nhdsWithin).and
    (((show ∀ᶠ t : ℝ in 𝓝 1, t < 2 from gt_mem_nhds (by norm_num)).and hi).filter_mono
      (nhdsWithin_le_nhds (s:=Ioi 1)))).exists
  exact ⟨t,ht,le_of_lt ht',hx⟩

lemma choose_tail [NeZero d] (ht : 1 < t) (hu : d*log t + coldGap d t < H₀)
    (hc : c < 1) (hb : 0 < b) (C S e : ℝ) :
    ∃ τ : ℝ, 0 < τ ∧ C * τ < b ∧ c < 1-τ ∧ 0 < spareHeat d e t τ ∧
      payEntropy d t S τ < H₀ := by
  have hd : 0 < (d:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have hg : 0 < coldGap d t := by
    rw [coldGap,sub_pos,div_lt_iff₀ (by nlinarith)]
    exact lt_mul_of_one_lt_right hd (by nlinarith)
  have h₁ : ∀ᶠ τ : ℝ in 𝓝 0, C*τ < b := by
    exact (show ContinuousAt (fun τ => C*τ) (0:ℝ) by fun_prop).tendsto.eventually
      (gt_mem_nhds (by simpa using hb))
  have h₂ : ∀ᶠ τ : ℝ in 𝓝 0, c < 1-τ := by
    exact (show ContinuousAt (fun τ : ℝ => 1-τ) 0 by fun_prop).tendsto.eventually
      (lt_mem_nhds (by simpa using hc))
  have h₃ : ∀ᶠ τ : ℝ in 𝓝 0, 0 < spareHeat d e t τ := by
    exact (show ContinuousAt (spareHeat d e t) 0 by unfold spareHeat; fun_prop).tendsto.eventually
      (lt_mem_nhds (by simpa [spareHeat] using hg))
  have h₄ : ∀ᶠ τ : ℝ in 𝓝 0, payEntropy d t S τ < H₀ := by
    exact (show ContinuousAt (payEntropy d t S) 0 by unfold payEntropy; fun_prop).tendsto.eventually
      (gt_mem_nhds (by simpa [payEntropy,coldGap] using hu))
  exact ((show ∀ᶠ τ : ℝ in 𝓝[>] 0, 0 < τ from self_mem_nhdsWithin).and
    ((h₁.and (h₂.and (h₃.and h₄))).filter_mono nhdsWithin_le_nhds)).exists

end P23081.V3

