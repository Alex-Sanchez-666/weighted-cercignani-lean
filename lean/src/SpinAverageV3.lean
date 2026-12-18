import PairSpin
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

open OrthogonalSpace
open scoped OrthogonalSpace

def orbit (F : Pair d → ℝ≥0∞) (p : Pair d) :=
  ∫⁻ Q, F (spinPair Q⁻¹ p) ∂spins d

@[fun_prop] lemma orbit_cont :
    Continuous (fun y : Pair d × Iso d => spinPair y.2⁻¹ y.1) :=
  (act_cont.comp (continuous_snd.inv.prodMk continuous_fst.fst)).prodMk
    (act_cont.comp (continuous_snd.inv.prodMk continuous_fst.snd))

variable {F : Pair d → ℝ≥0∞}

@[fun_prop] lemma orbit_meas (h : Measurable F) : Measurable (orbit F) :=
  (h.comp orbit_cont.measurable).lintegral_prod_right'

lemma orbit_same (h : Measurable F) {p q : Pair d} (he : chord p = chord q) :
    orbit F p = orbit F q := by
  obtain ⟨R,rfl⟩ := pair_transitive he
  have hm : Measurable (fun Q : Iso d => F (spinPair Q⁻¹ (spinPair R p))) :=
    h.comp (orbit_cont.measurable.comp (measurable_const.prodMk measurable_id))
  unfold orbit
  rw [← (spin_shift R).lintegral_comp hm]
  apply lintegral_congr
  intro Q
  simp only [mul_inv_rev]
  congr 1
  change spinPair Q⁻¹ p = spinPair (Q⁻¹*R⁻¹) (spinPair R p)
  have hh (k : Dir d) : turn (Q⁻¹*R⁻¹) (turn R k) = turn Q⁻¹ k := by
    apply Subtype.ext
    change Q.symm (R.symm (R k.val)) = Q.symm k.val
    simp
  exact Prod.ext (hh _).symm (hh _).symm

lemma orbit_integral (h : Measurable F) :
    (∫⁻ p, orbit F p ∂surfPair d) = ∫⁻ p, F p ∂surfPair d := by
  unfold orbit
  rw [lintegral_lintegral_swap (f := fun p (Q : Iso d) => F (spinPair Q⁻¹ p)) (h.comp orbit_cont.measurable).aemeasurable]
  simp_rw [fun Q : Iso d => (spinPair_preserves Q⁻¹).lintegral_comp h]
  simp

end P23081.V3

