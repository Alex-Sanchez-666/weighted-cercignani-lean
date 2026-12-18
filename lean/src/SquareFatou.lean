import ClassifyLimit
import MaxwellEnergy
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {u : ℕ → Vel d → ℝ} {v : Vel d → ℝ}

theorem Strong2.ae (ht : Strong2 u v) (hu : ∀ n, SqInt (u n)) (hv : SqInt v) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ x, Tendsto (fun n => u (φ n) x) atTop (𝓝 (v x)) := by
  obtain ⟨φ,hφ,h⟩ := (tendstoInMeasure_of_tendsto_Lp (ht.to_vec hu hv)).exists_seq_tendsto_ae
  refine ⟨φ,hφ,?_⟩
  have hh : ∀ᵐ x, ∀ n, (hu n).vec x = u n x := ae_all_iff.mpr fun n => (hu n).mem.coeFn_toLp
  filter_upwards [hh,h,hv.mem.coeFn_toLp] with x hx ht' he
  change Tendsto (fun i => (hu (φ i)).vec x) _ (𝓝 (hv.vec x)) at ht'
  change hv.vec x = v x at he
  simpa only [hx,he] using ht'

lemma lintegral_limit {E : Type*} [MeasureSpace E] {f : ℕ → E → ℝ≥0∞} {g : E → ℝ≥0∞}
    (hf : ∀ n, Measurable (f n)) (h : ∀ᵐ x, Tendsto (fun n => f n x) atTop (𝓝 (g x)))
    {C : ℝ≥0∞} (hb : ∀ᶠ n in atTop, (∫⁻ x, f n x) ≤ C) : (∫⁻ x, g x) ≤ C := by
  have he : g =ᵐ[volume] (fun x => liminf (fun n => f n x) atTop) := by
    filter_upwards [h] with x hx using hx.liminf_eq.symm
  rw [lintegral_congr_ae he]
  refine (lintegral_liminf_le hf).trans (liminf_le_of_le (h:=?_))
  intro a ha
  obtain ⟨n,hn,hc⟩ := (ha.and hb).exists
  exact hn.trans hc

lemma sqCost_limit (hu : ∀ n, Measurable (u n))
    (ht : ∀ᵐ x, Tendsto (fun n => u n x) atTop (𝓝 (v x)))
    {C : ℝ≥0∞} (hb : ∀ᶠ n in atTop, sqCost (u n) ≤ C) : sqCost v ≤ C := by
  apply lintegral_limit (f:=fun n => field2 (u n)) (fun n => field2_meas (hu n)) _ hb
  filter_upwards [ht] with x hx using (ENNReal.continuous_ofReal.tendsto _).comp (hx.pow 2)

theorem Strong2.of_cost (hu : ∀ n, SqInt (u n)) (hv : SqInt v)
    (ht : Tendsto (fun n => sqCost (u n-v)) atTop (𝓝 0)) : Strong2 u v := by
  have hh := (ENNReal.tendsto_toReal (by simp : (0 : ℝ≥0∞) ≠ ⊤)).comp ht
  simpa only [comp_def,fun n => ((hu n).sub hv).cost,ENNReal.toReal_ofReal (mass2_nn _),
    ENNReal.toReal_zero] using hh

lemma fixed_tight (hv : SqInt v) : Tight2 (fun _ => v) := by
  intro ε he
  have hi : sqCost v ≠ ⊤ := by rw [hv.cost]; finiteness
  obtain ⟨R,hR,h⟩ := ((eventually_ge_atTop 1).and
    (ENNReal.tendsto_nhds_zero.mp (offBall_decay (field2_meas hv.meas) hi) _ he)).exists
  exact ⟨R,hR,Eventually.of_forall fun _ => h⟩

end P23081.V3

