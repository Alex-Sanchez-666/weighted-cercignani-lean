import TightSquares
import BallSubsequence
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {u : ℕ → Vel d → ℝ} {s : ℕ → ℝ}
def tolerance (n : ℕ) := ENNReal.ofReal (1 / ((n : ℝ)+1))
lemma tol_lim : Tendsto tolerance atTop (𝓝 0) := by
  simpa only [comp_def,ENNReal.ofReal_zero] using
    (ENNReal.continuous_ofReal.tendsto _).comp tendsto_one_div_add_atTop_nhds_zero_nat

def Mesh (u : ℕ → Vel d → ℝ) (s : ℕ → ℝ) :=
  ∀ k : ℕ, 0 < s k ∧ ∃ e : ℝ, 2*2^d * ENNReal.ofReal e ≤ tolerance k ∧
    ∀ᶠ i : ℕ × ℕ in atTop, ∀ x : Vel d, ‖x‖ ≤ 2*s k →
      mass2 (slide x (u i.1-u i.2) - (u i.1-u i.2)) ≤ e

theorem TranslateSmall.mesh (h : TranslateSmall u) (hu : ∀ n, SqInt (u n)) :
    ∃ s, Mesh u s := by
  unfold Mesh
  apply Classical.axiomOfChoice (r:=fun k (s : ℝ) =>
    0 < s ∧ ∃ e : ℝ, 2*2^d * ENNReal.ofReal e ≤ tolerance k ∧
      ∀ᶠ i : ℕ × ℕ in atTop, ∀ x : Vel d, ‖x‖ ≤ 2*s →
      mass2 (slide x (u i.1-u i.2) - (u i.1-u i.2)) ≤ e)
  intro k
  have ht : 0 < tolerance k := by unfold tolerance; positivity
  obtain ⟨e,he,he'⟩ := small_real (by finiteness : (2*2^d:ℝ≥0∞) ≠ ⊤) ht
  obtain ⟨r,hr,hh⟩ := h (e/4) (by positivity)
  refine ⟨r/2,by positivity,e,he',?_⟩
  filter_upwards [pair_late hh] with i hBoth
  obtain ⟨h₁,h₂⟩ := hBoth
  intro x hx
  have hx' : ‖x‖ ≤ r := by linarith
  exact (slide_diff (hu _) (hu _) x).trans (by linarith [h₁ x hx',h₂ x hx'])

theorem Mesh.subseq (h : Mesh u s) {φ : ℕ → ℕ} (hf : StrictMono φ) :
    Mesh (u ∘ φ) s := by
  intro k
  obtain ⟨hs,e,he,hh⟩ := h k
  refine ⟨hs,e,he,?_⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp hh
  filter_upwards [eventually_ge_atTop N] with i hi
  exact hN (φ i.1,φ i.2) ⟨hi.1.trans (hf.id_le _),hi.2.trans (hf.id_le _)⟩

end P23081.V3

