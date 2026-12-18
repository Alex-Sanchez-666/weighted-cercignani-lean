import TraceCircle
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

open OrthogonalSpace
open scoped OrthogonalSpace

lemma turn_total {g : Dir d → ℝ≥0∞} (hg : Measurable g) (k : Dir d) :
    surf d univ * (∫⁻ Q, g (turn Q⁻¹ k) ∂spins d) = ∫⁻ x, g x ∂surf d := by
  have h (x : Dir d) :
      (∫⁻ Q, g (turn Q⁻¹ k) ∂spins d) = ∫⁻ Q, g (turn Q⁻¹ x) ∂spins d :=
    orbit_same (F:=fun p => g p.1) (hg.comp measurable_fst) (p:=(k,k)) (q:=(x,x))
      (by simp [chord])
  have hm : Measurable (fun a : Dir d × Iso d => g (turn a.2⁻¹ a.1)) :=
    hg.comp (act_cont.comp (continuous_snd.inv.prodMk continuous_fst)).measurable
  calc
    _ = ∫⁻ _x, (∫⁻ Q, g (turn Q⁻¹ k) ∂spins d) ∂surf d := by
          rw [lintegral_const,mul_comm]
    _ = ∫⁻ x, ∫⁻ Q, g (turn Q⁻¹ x) ∂spins d ∂surf d := lintegral_congr h
    _ = _ := by
          rw [lintegral_lintegral_swap (f:=fun x Q => g (turn Q⁻¹ x)) hm.aemeasurable]
          simp_rw [fun Q : Iso d => (turn_preserves Q⁻¹).lintegral_comp hg]
          simp

end P23081.V3

