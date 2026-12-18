import CappedDensity
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {L : ℝ} {W P : ℝ → ℝ}

theorem capped_moment [NeZero d] (hl : 1 < L) :
    ∃ M : ℝ, ∀ f : Density d, Capped L f → moment (1/4) 2 f ≤ ENNReal.ofReal M := by
  let c := L * (2*π)^(-(d:ℝ)/2)
  have hp := zero_lt_one.trans hl
  have hc : 0 < c := by unfold c; positivity
  have hi := (gauss_int (d:=d) (show 0 < (1:ℝ)/4 by norm_num)).const_mul c
  refine ⟨_,fun f hf => le_trans ?_ (ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall fun _ => mul_nonneg hc.le (exp_pos _).le)).symm.le⟩
  apply lintegral_mono_ae
  filter_upwards [hf.top] with x hx
  apply ENNReal.ofReal_le_ofReal
  rw [Real.rpow_two]
  refine (mul_le_mul_of_nonneg_left hx (exp_pos _).le).trans_eq ?_
  unfold maxwell c
  rw [← mul_assoc L, mul_left_comm,← exp_add]
  congr 2
  ring

theorem Radial.compare_all (hw : Radial W) (hp : Profile P) (hb : Below W P) :
    ∃ C : ℝ, 0 < C ∧ ∀ x, 0 ≤ x → W x ≤ C * P (max 1 x) := by
  obtain ⟨k,hk,hu⟩ := hb
  obtain ⟨R,hr⟩ := eventually_atTop.1 (hu.and (eventually_ge_atTop (1:ℝ)))
  have hR := (hr R le_rfl).2
  obtain ⟨c,hc,hc'⟩ := hp.floor_on hR
  obtain ⟨u,hs⟩ := hw.bounded R
  refine ⟨max k (u/c),lt_max_of_lt_left hk,?_⟩
  intro x hx
  rcases le_total x R with h|h
  · have ht := le_max_left (1:ℝ) x
    have ha := (hc' _ ht (max_le hR h)).trans
      (div_le_self (hp.pos _ ht).le (one_le_pow₀ ht))
    exact (hs _ hx h).trans (((div_le_iff₀ hc).mp (le_max_right k _)).trans
      (mul_le_mul_of_nonneg_left ha (hk.le.trans (le_max_left _ _))))
  rw [max_eq_right (hR.trans h)]
  exact (hr _ h).1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hp.pos _ (hR.trans h)).le)

end P23081.V3

