import Paper
import PaperProjection
open MeasureTheory Real Set Filter Topology InformationTheory
open scoped ContDiff
namespace P23081
variable {a b : ℝ} {g w : ℝ → ℝ}

theorem closedShell (hg : Continuous g) :
    tsupport g ⊆ Icc a b ↔ Function.support g ⊆ Ioo a b := by
  constructor
  · intro hs
    have ho : IsOpen (Function.support g) := isOpen_ne_fun hg continuous_const
    rw [← interior_Icc]
    exact interior_maximal (Subset.trans (subset_tsupport g) hs) ho
  intro hs
  exact closure_minimal (hs.trans Ioo_subset_Icc_self) isClosed_Icc

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [CompleteSpace V]

omit [FiniteDimensional ℝ V] [CompleteSpace V] in
theorem shellIntegral (ha : 0 < a) (hs : Function.support g ⊆ Ioo a b) (v : ℝ → V) :
    (∫ x : R3, (M x * g ‖x‖) • v ‖x‖) = ∫ r, g r • v r ∂μR := by
  simp_rw [mul_smul]
  apply radiusIntegral (fun r => g r • v r)
  intro r hr
  have he : g r = 0 := by
    by_contra hh
    exact (not_lt.mpr hr) (lt_trans ha (hs hh).1)
  simp [he]

theorem paperRange (ha : 0 < a) (hab : a < b) (v : ℝ → V)
    (hv : ∀ r ∈ Icc a b, ContDiffAt ℝ ∞ v r) (y : V) :
    (∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ tsupport g ⊆ Icc a b ∧
      ContDiff ℝ ∞ (fun x : R3 => g ‖x‖) ∧
      Integrable (fun r => g r • v r) μR ∧ (∫ x : R3, (M x*g ‖x‖) • v ‖x‖) = y) ↔
    ∀ m : V →L[ℝ] ℝ, (∀ r ∈ Ioo a b, m (v r) = 0) → m y = 0 := by
  rw [← annulusRange μR hab v hv]
  constructor
  · rintro ⟨g,hg,hs,_,hi,he⟩
    have h := (closedShell hg.continuous).mp hs
    exact ⟨g,hg,h,hi,(shellIntegral ha h v).symm.trans he⟩
  rintro ⟨g,hg,hs,hi,he⟩
  refine ⟨g,hg,(closedShell hg.continuous).mpr hs,?_,hi,(shellIntegral ha hs v).trans he⟩
  rw [show (fun x : R3 => g ‖x‖) = liftG (translate g) from funext fun x => (translate_norm g x).symm]
  exact (onShell ha hg hs).1
end P23081
