import PhaseKernel
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

open Metric
open scoped ContDiff
variable {e : ℝ} {p : Phase d}

lemma kernel_shift (he : 0 < e) (p : Phase d) :
    (∫ x, phaseKernel he (p-x)) = 1 := by
  have h (x : Phase d) : phaseKernel he (p-x) = phaseKernel he (-p+x) := by
    rw [neg_add_eq_sub,← neg_sub p x]
    simp [phaseKernel,radialBump,phaseSq,norm_sub_rev p.1 x.1,norm_sub_rev p.2 x.2]
  simp_rw [h]
  exact (integral_add_left_eq_self (phaseKernel he) (-p)).trans (kernel_mass d he)

lemma kernel_support (he : 0 < e) (p : Phase d) :
    tsupport (fun x => phaseKernel he (p-x)) ⊆ closedBall p e := by
  apply closure_minimal _ isClosed_closedBall
  intro x hx
  rw [mem_closedBall,dist_eq_norm_sub']
  exact le_of_not_gt (fun h => hx (kernel_outer he h.le))

lemma kernel_compact (he : 0 < e) :
    HasCompactSupport (phaseKernel (d:=d) he) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0:Phase d) e) fun p hp => ?_
  rw [mem_closedBall,dist_zero_right,not_le] at hp
  exact kernel_outer he hp.le

def regularize (he : 0 < e) (F : Phase d → ℝ) (p : Phase d) :=
  ∫ x, F x * phaseKernel he (p-x)

variable {F : Phase d → ℝ} {s : ℕ → ℝ}

theorem kernel_approx (hs : ∀ n, 0 < s n) (hz : Tendsto s atTop (𝓝 0))
    (hf : LocallyIntegrable F) :
    ∀ᵐ p, Tendsto (fun n => regularize (hs n) F p) atTop (𝓝 (F p)) := by
  filter_upwards [(Besicovitch.vitaliFamily volume).ae_tendsto_average_norm_sub hf] with p hp
  have h' : Tendsto s atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨hz,Eventually.of_forall hs⟩
  have ht := (hp.comp (Besicovitch.tendsto_filterAt volume p)).comp h'
  simp only at ht
  have hq := tendsto_integral_smul_of_tendsto_average_norm_sub
    (g:=fun n x => phaseKernel (hs n) (p-x)) ((2:ℝ)^Module.finrank ℝ (Phase d)) ht
    (Eventually.of_forall fun _ => hf.integrableOn_isCompact (isCompact_closedBall _ _))
    (tendsto_const_nhds.congr (fun n => (kernel_shift (hs n) p).symm))
    (Eventually.of_forall fun n => (subset_tsupport _).trans (kernel_support (hs n) p))
    (Eventually.of_forall fun n x => kernel_bound (hs n) p (p-x))
  simpa only [regularize,smul_eq_mul,mul_comm (phaseKernel _ _)] using hq

end P23081.V3

