import MixedIteration
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {u : ℕ → Vel d → ℝ} {v : Vel d → ℝ} {M : ℝ}

lemma edge2_sum {F : Phase d → ℝ} (hf : SqInt F) (G : Phase d → ℝ) (δ R : ℝ) :
    edge2 δ R (F+G) ≤ 2 * (edge2 δ R F + edge2 δ R G) := by
  rw [edge2,edge2,edge2,← lintegral_add_left (field2_meas hf.meas),
    ← lintegral_const_mul' _ _ (by finiteness : (2:ℝ≥0∞) ≠ ⊤)]
  apply lintegral_mono; intro p; exact sum_sq_le _ _

lemma variation_ends (hu : ∀ n, SqInt (u n)) (hb : ∀ n, mass2 (u n) ≤ M)
    (ht : Tight2 u) (hv : SqInt v) (hd : Diffuse (fun _ => v)) :
    Ends (fun n => variation (u n) v) := by
  have hh := tensor_ends hu (fun _ => hv) hb (fun _ => le_rfl) ht (fixed_tight hv) hd
  intro ε he
  obtain ⟨b,hb,hb'⟩ := small_coefficient (by finiteness : (2:ℝ≥0∞) ≠ ⊤) he
  obtain ⟨δ,R,hδ,hR,hk,h⟩ := hh _ hb
  refine ⟨δ,R,hδ,hR,hk,?_⟩
  filter_upwards [h] with n hn
  have hi := (hu n).tensor hv
  have ht : tensor2 v (u n) = tensor2 (u n) v ∘ Prod.swap := by ext; simp [tensor2,mul_comm]
  rw [variation,ht]
  refine (edge2_sum hi _ _ _).trans ?_
  rw [edge2_swap hi]
  exact (mul_le_mul_of_nonneg_left (add_le_add hn hn) (zero_le _)).trans hb'

lemma fixed_diffuse [NeZero d] {C : ℝ} (h : ∀ x, (v x)^2 ≤ C) :
    Diffuse (fun _ => v) := by
  intro ε he
  obtain ⟨δ,hδ,hb⟩ := volBall_tiny (d:=d) (ENNReal.ofReal_ne_top (r:=C)) he
  refine ⟨δ,hδ,Eventually.of_forall fun n x => ?_⟩
  refine (setLIntegral_mono' measurableSet_closedBall (g:=fun _ => ENNReal.ofReal C)
    fun y _ => ENNReal.ofReal_le_ofReal (h y)).trans ?_
  simpa only [setLIntegral_const,volBall_center,mul_comm] using hb

theorem compact_variation (hd : 2 ≤ d) (hu : ∀ n, SqInt (u n)) (hb : ∀ n, mass2 (u n) ≤ M)
    (ht : Tight2 u) (hv : SqInt v) (hc : Continuous v) (hp : 0 < mass2 v)
    (hs : SpinClose (fun n => variation (u n) v)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ w : Vel d → ℝ, SqInt w ∧ Strong2 (u ∘ φ) w ∧
      Invariant (variation w v) := by
  obtain ⟨φ,hφ,w,hw,h⟩ := compact_square hu hb ht (translate_mixed hd hu hb hv hc hp hs)
  have hk : Strong2 (fun _ => v) v := by simp [Strong2,mass2]
  have ha := h.tensor hk (fun n => hu _) (fun _ => hv) hw hv
  have hb' := hk.tensor h (fun _ => hv) (fun n => hu _) hv hw
  have he := ha.add hb' (fun n => (hu _).tensor hv) (fun n => hv.tensor (hu _))
    (hw.tensor hv) (hv.tensor hw)
  refine ⟨φ,hφ,w,hw,h,?_⟩
  exact (hs.subseq hφ).limit (fun n => (hu _).variation hv) (hw.variation hv) he

end P23081.V3

