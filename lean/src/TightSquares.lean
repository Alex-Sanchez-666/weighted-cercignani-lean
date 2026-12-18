import BulkEstimate
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

def Tight2 (u : ℕ → Vel d → ℝ) :=
  ∀ ε : ℝ≥0∞, 0 < ε → ∃ R : ℝ, 1 ≤ R ∧ ∀ᶠ n in atTop, tail2 R (u n) ≤ ε

variable {u v : Vel d → ℝ} {R : ℝ}

lemma tail2_diff (hu : SqInt u) (_hv : SqInt v) (R : ℝ) :
    tail2 R (u-v) ≤ 2 * (tail2 R u + tail2 R v) := by
  have hm : Measurable (fun x => ENNReal.ofReal ((u x)^2)) := (hu.meas.pow_const _).ennreal_ofReal
  simp only [tail2,offBall,tailFn,lintegral_indicator (tailMeasSet _)]
  rw [← lintegral_add_left hm,← lintegral_const_mul' _ _ (by finiteness : (2:ℝ≥0∞) ≠ ⊤)]
  apply lintegral_mono; intro x
  simpa only [Pi.sub_apply,sub_eq_add_neg,neg_sq] using sum_sq_le (u x) (-v x)

lemma slide_diff (hu : SqInt u) (hv : SqInt v) (x : Vel d) :
    mass2 (slide x (u-v)-(u-v)) ≤ 2*(mass2 (slide x u-u)+mass2 (slide x v-v)) := by
  have he : slide x (u-v) - (u-v) = (slide x u-u)-(slide x v-v) := by
    rw [show slide x (u-v) = slide x u-slide x v from rfl]; abel
  rw [he]
  exact mass2_sub_le ((hu.slide x).sub hu) ((hv.slide x).sub hv)

lemma Tight2.subseq {U : ℕ → Vel d → ℝ} (h : Tight2 U) {φ : ℕ → ℕ} (hf : StrictMono φ) :
    Tight2 (U ∘ φ) := by
  intro ε he
  obtain ⟨R,hR,hh⟩ := h ε he
  exact ⟨R,hR,hf.tendsto_atTop.eventually hh⟩

lemma pair_late {P : ℕ → Prop} (h : ∀ᶠ n in atTop, P n) :
    ∀ᶠ i : ℕ × ℕ in atTop, P i.1 ∧ P i.2 := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  filter_upwards [eventually_ge_atTop (N,N)] with i hi
  exact ⟨hN _ hi.1,hN _ hi.2⟩

lemma Tight2.pairs {u : ℕ → Vel d → ℝ} (h : Tight2 u) (hu : ∀ n, SqInt (u n))
    {ε : ℝ≥0∞} (he : 0 < ε) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ᶠ i : ℕ × ℕ in atTop, tail2 R (u i.1-u i.2) ≤ ε := by
  obtain ⟨δ,hδ,hδ'⟩ := small_coefficient (by finiteness : (2:ℝ≥0∞) ≠ ⊤) he
  obtain ⟨R,hR,hh⟩ := h _ hδ
  refine ⟨R,hR,?_⟩
  filter_upwards [pair_late hh] with i hBoth
  obtain ⟨h₁,h₂⟩ := hBoth
  exact (tail2_diff (hu _) (hu _) R).trans ((mul_le_mul_of_nonneg_left (add_le_add h₁ h₂)
    (zero_le _)).trans hδ')

end P23081.V3

