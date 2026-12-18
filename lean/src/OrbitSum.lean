import OrbitArc
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

def inc (Z : Dir d → ℝ) (p : Pair d) := ENNReal.ofReal ((Z p.2 - Z p.1)^2)
@[fun_prop] theorem inc_meas {Z : Dir d → ℝ} (h : Measurable Z) : Measurable (inc Z) := by
  unfold inc; fun_prop

theorem inc_path (Z : Dir d → ℝ) (p : Pair d) (n : ℕ) :
    inc Z (ends n p) ≤ n * ∑ i ∈ Finset.range n, inc Z (step^[i] p) := by
  have h := ENNReal.ofReal_le_ofReal (path_bound (fun i => Z (pt i p)) n)
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast,
    ENNReal.ofReal_sum_of_nonneg (by intros; exact sq_nonneg _)] at h
  simp only [pt_zero, pt_succ] at h
  exact h

variable {w : ℝ → ℝ≥0∞} {Z : Dir d → ℝ}
theorem inc_orbit (hw : Measurable w) (hZ : Measurable Z) (n : ℕ) :
    (∫⁻ p, w (arc p) * inc Z (ends n p) ∂surfPair d) ≤
      n^2 * ∫⁻ p, w (arc p) * inc Z p ∂surfPair d := by
  have hf : Measurable (fun p => w (arc p) * inc Z p) :=
    (hw.comp arc_cont.measurable).mul (inc_meas hZ)
  have hx (i : ℕ) := (step_preserves.iterate i).lintegral_comp hf
  simp only [iter_arc] at hx
  calc
    _ ≤ ∫⁻ p, (n : ℝ≥0∞) * ∑ i ∈ Finset.range n, w (arc p) * inc Z (step^[i] p) ∂surfPair d := by
      apply lintegral_mono; intro p
      dsimp
      rw [← Finset.mul_sum,mul_left_comm]
      exact mul_le_mul_of_nonneg_left (inc_path Z p n) (zero_le _)
    _ = _ := by
      rw [lintegral_const_mul' _ _ (by finiteness), lintegral_finset_sum]
      · simp_rw [hx]
        rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,← mul_assoc,← sq]
      · exact fun i _ => (hw.comp arc_cont.measurable).mul
          ((inc_meas hZ).comp (step_preserves.iterate i).measurable)

def sliceW (w : ℝ → ℝ≥0∞) (N : ℝ → ℕ) (n : ℕ) (θ : ℝ) :=
  if N θ = n then w θ else 0

variable {N : ℝ → ℕ}

@[fun_prop] lemma sliceW_meas (hw : Measurable w) (hN : Measurable N) (n : ℕ) :
    Measurable (sliceW w N n) :=
  Measurable.ite (hN (measurableSet_singleton n)) hw measurable_const

theorem arc_split (hw : Measurable w) (hN : Measurable N)
    {F : ℕ → Pair d → ℝ≥0∞} (hF : ∀ i, Measurable (F i)) :
    (∫⁻ p, w (arc p) * F (N (arc p)) p ∂surfPair d) =
    ∑' n, ∫⁻ p, sliceW w N n (arc p) * F n p ∂surfPair d := by
  rw [← lintegral_tsum (f:=fun i p => sliceW w N i (arc p) * F i p)
    (fun i => (((sliceW_meas hw hN i).comp arc_cont.measurable).mul (hF i)).aemeasurable)]
  refine lintegral_congr fun p => ?_
  rw [tsum_eq_single (N (arc p))]
  · simp [sliceW]
  · intro i hi
    simp [sliceW,Ne.symm hi]

def finalPair (N : ℝ → ℕ) (p : Pair d) := ends (N (arc p)) p

@[fun_prop] theorem finalPair_meas (hN : Measurable N) : Measurable (finalPair (d:=d) N) := by
  have h : Measurable (fun t : ℕ × Pair d => ends t.1 t.2) :=
    measurable_from_prod_countable_right fun n => (ends_cont n).measurable
  exact h.comp ((hN.comp arc_cont.measurable).prodMk measurable_id)

theorem orbit_symm (hw : Measurable w) (hN : Measurable N)
    {F : Pair d → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ p, w (arc p) * F (finalPair N p).swap ∂surfPair d) =
    ∫⁻ p, w (arc p) * F (finalPair N p) ∂surfPair d := by
  unfold finalPair
  rw [arc_split hw hN (F:=fun n p => F (ends n p).swap)
      (fun n => hF.comp (measurable_swap.comp (ends_cont n).measurable)),
    arc_split hw hN (F:=fun n p => F (ends n p)) (fun n => hF.comp (ends_cont n).measurable)]
  apply tsum_congr; intro n
  have h := (revPath_preserves n).lintegral_comp
    (f:=fun p => sliceW w N n (arc p) * F (ends n p))
    (((sliceW_meas hw hN n).comp arc_cont.measurable).mul (hF.comp (ends_cont n).measurable))
  simpa only [revPath_arc,ends_revPath] using h

end P23081.V3

