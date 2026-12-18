import SpinCorrelation
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

def SpinClose (U : ℕ → Phase d → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ Q : Iso d, mass2 (U n ∘ collide Q - U n) ≤ ε

def SameCorr (F : Phase d → ℝ) (δ : ℝ) :=
  ∀ (Q : Iso d) (p : Phase d), |corr F (collide Q p)-corr F p| ≤ δ

lemma spin_delta (M : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ 2*√M*√δ ≤ ε := by
  have ht : Tendsto (fun x : ℝ => 2 * √M * √x) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((continuous_sqrt.tendsto (0:ℝ)).const_mul (2*√M)).mono_left nhdsWithin_le_nhds
  obtain ⟨δ,hδ,hh⟩ := ((eventually_mem_nhdsWithin).and (ht.eventually (gt_mem_nhds he))).exists
  exact ⟨δ,hδ,hh.le⟩

variable {U : ℕ → Phase d → ℝ} {M ε : ℝ}

theorem SpinClose.same (h : SpinClose U) (hs : ∀ n, SqInt (U n)) (hm : ∀ n, mass2 (U n) ≤ M)
    (he : 0 < ε) : ∀ᶠ n in atTop, SameCorr (U n) ε := by
  obtain ⟨δ,hδ,hδ'⟩ := spin_delta M he
  filter_upwards [h δ hδ] with n hn
  intro Q p
  refine (corr_spin (hs n) Q p).trans (le_trans ?_ hδ')
  exact mul_le_mul (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (hm n)) (by norm_num))
    (sqrt_le_sqrt (hn Q)) (by positivity) (by positivity)

lemma SameCorr.radial {F : Phase d → ℝ} (h : SameCorr F ε) {x y : Vel d} (hx : ‖x‖ = ‖y‖) :
    |corr F (x,-x) - corr F (y,-y)| ≤ ε := by
  obtain ⟨Q,hQ⟩ := radial_collision hx.symm
  exact hQ ▸ h Q (y,-y)

lemma SameCorr.perp {F : Phase d → ℝ} (h : SameCorr F ε) {x y : Vel d} (hx : ⟪x,y⟫ = 0) :
    |corr F (x+y,0) - corr F (x,y)| ≤ ε := by
  obtain ⟨Q,hQ⟩ := split_collision hx
  exact hQ ▸ h Q (x,y)

end P23081.V3

