import PositiveBand
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {b : ℝ → ℝ} {a : ℝ → ℝ≥0∞} {Z : Dir d → ℝ}

def uniformGap (d : ℕ) (a : ℝ → ℝ≥0∞) :=
  ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ Z : Dir d → ℝ, Measurable Z →
  ∀ T : Dir d → Dir d, MeasurePreserving T (surf d) (surf d) →
    (∫⁻ k, inc Z (k,T k) ∂surf d) ≤ C * form a Z

def gapAll (d : ℕ) (a : ℝ → ℝ≥0∞) :=
  ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ Z : Dir d → ℝ, Measurable Z →
    (∫⁻ p, inc Z p ∂surfPair d) ≤ C * form a Z

theorem uniform_of_patch (ha : Measurable a) (h : GoodPatch a (univ : Set (Pair d))) :
    uniformGap d a := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C * (1+1+surf d univ),by finiteness,?_⟩
  intro Z hZ T ht
  have hm := edge_meas ha hZ
  calc
    _ ≤ ∫⁻ k, C * (edge a Z k + edge a Z (T k) + form a Z) ∂surf d :=
      lintegral_mono fun k => h (k,T k) (mem_univ _) Z hZ
    _ = _ := by
      rw [lintegral_const_mul' _ _ hC,lintegral_add_right _ measurable_const,lintegral_add_left hm,
        ht.lintegral_comp hm,lintegral_const]
      unfold form
      ring

theorem gap_of_patch (ha : Measurable a) (h : GoodPatch a (univ : Set (Pair d))) :
    gapAll d a := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C * (surf d univ + surf d univ + surf d univ * surf d univ), by finiteness,?_⟩
  intro Z hZ
  have hm := edge_meas ha hZ
  rw [lintegral_prod _ (inc_meas hZ).aemeasurable]
  calc
    _ ≤ ∫⁻ x, ∫⁻ y, C * (edge a Z x + edge a Z y + form a Z) ∂surf d ∂surf d :=
      lintegral_mono fun x => lintegral_mono fun y => h (x,y) (mem_univ _) Z hZ
    _ = _ := by
      simp_rw [lintegral_const_mul' C _ hC,lintegral_add_right _ measurable_const,
        lintegral_add_left measurable_const,lintegral_const]
      rw [lintegral_add_right _ measurable_const,
        lintegral_mul_const _ hm,lintegral_const]
      unfold form
      ring

theorem Angular.uniform_gap (h : Angular d b) : uniformGap d (foldB b) :=
  uniform_of_patch (foldB_meas h.meas) h.pointwise_gap

theorem Angular.fixed_gap (h : Angular d b) : gapAll d (foldB b) :=
  gap_of_patch (foldB_meas h.meas) h.pointwise_gap

end P23081.V3

