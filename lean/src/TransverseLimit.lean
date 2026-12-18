import SignedSpin
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

def Transverse (g : Vel d → ℝ) :=
  ∀ a b c, (∫ x, perturb (perturb g) x * quad a b c x) = 0

variable {u : ℕ → Vel d → ℝ} {v : Vel d → ℝ} {b : ℝ → ℝ} {γ : ℝ}

lemma transverse_limit [NeZero d] (hu : ∀ n, SqInt (u n))
    (hv : SqInt v) (hh : ∀ n, Transverse (u n))
    (hs : Strong2 (perturb ∘ u) v) : MomentFree (perturb v) := by
  refine ⟨bell_cont.measurable.mul hv.meas,perturb_finite hv,?_⟩
  intro a b c
  have h₀ : Strong2 (fun _ => fun x => quad a b c x * bell x)
      (fun x => quad a b c x * bell x) := by simp [Strong2,mass2]
  have hp := hs.pair h₀ (fun n => (hu n).damp) (fun _ => thermal_test a b c)
    hv (thermal_test a b c)
  simp only [comp_apply,← thermal_pair,hh _ _ _ _] at hp
  exact tendsto_nhds_unique hp tendsto_const_nhds

lemma Angular.signed_tight (h : Angular d b) (hu : ∀ n, SqInt (u n))
    (hb : ∀ n, mass2 (perturb (u n)) = 1)
    (hd : ∀ n, dirForm (product γ b) (changePair (u n)) ≤ stepFee n) :
    Tight2 (perturb ∘ u) := by
  obtain ⟨C,hC,hc⟩ := h.linear_bound γ
  obtain ⟨K,hK,hk⟩ := (h.profiles γ).1.signed_lift d
  apply tight_of_lift (C:=K*(C*(1+1))) (by finiteness)
  intro n
  apply (hk _).trans
  apply mul_le_mul_of_nonneg_left _ (zero_le _)
  apply (hc (hu n)).trans
  rw [(hu n).damp.cost,hb,ENNReal.ofReal_one]
  exact mul_le_mul_of_nonneg_left (add_le_add ((hd n).trans (stepFee_one _)) le_rfl) (zero_le _)

theorem Angular.signed_contradiction (h : Angular d b) (hu : ∀ n, SqInt (u n))
    (hh : ∀ n, Transverse (u n)) (hb : ∀ n, mass2 (perturb (u n)) = 1)
    (hd : ∀ n, dirForm (product γ b) (changePair (u n)) ≤ stepFee n) : False := by
  haveI : NeZero d := ⟨by have := h.dim; omega⟩
  have hk := h.signed_tight hu hb hd
  have hs := h.signed_close hu (fun n => (hb n).le) hk hd
  obtain ⟨φ,hφ,v,hv,hc,hj⟩ := compact_variation (u:=perturb ∘ u) h.dim
    (fun n => (hu n).damp) (fun n => (hb n).le) hk anchorM_sq anchorM_cont anchorM_mass hs
  have hf := transverse_limit (u:=u ∘ φ) (fun n => hu _) hv (fun n => hh _) hc
  have hz := perturb_zero h.dim hj hf
  have h1 : mass2 v = 1 := by
    apply tendsto_nhds_unique (hc.mass (fun n => (hu _).damp) hv)
    simp only [comp_apply,hb]
    exact tendsto_const_nhds
  have h0 : mass2 v = 0 := by
    apply (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg (v x)) hv.int).mpr
    filter_upwards [hz] with x hx
    simp [hx]
  linarith

end P23081.V3

