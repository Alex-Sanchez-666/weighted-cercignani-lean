import FirstLift
import NormalGas
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {H₀ : ℝ} {f : ℕ → Vel d → ℝ} {v : Vel d → ℝ}

lemma normal_limit (h : ∀ n, Gas H₀ (f n)) (hv : SqInt v)
    (ht : Strong2 (root ∘ f) v) (he : Tight2 (liftE ∘ root ∘ f)) :
    NormalGas (fun x => v x ^ 2) := by
  have hu : ∀ n, SqInt ((root ∘ f) n) := fun n => (h n).root_sq
  have hi : ∀ n, SqInt (liftE ((root ∘ f) n)) := fun n => (h n).lift_sq
  have hj := ht.lift_int hu hv (C:=d) (by finiteness) (fun n => (h n).lift_cost.le)
  have hk := ht.lift hu hv hi hj he
  refine ⟨hv.meas.pow_const _,hv.int,?_,?_,?_,?_⟩
  · apply tendsto_nhds_unique (ht.mass hu hv)
    simp only [comp_apply,fun n => (h n).root_mass]
    exact tendsto_const_nhds
  · intro b
    have hh := (Strong2.moment b hu hv hi hj hk).pair ht
      (fun n => liftB_sq b (hu n) (hi n)) hu (liftB_sq b hv hj) hv
    simp only [comp_apply,pair_first] at hh
    apply tendsto_nhds_unique hh
    simp only [root,fun n x => Real.sq_sqrt ((h n).pos x),fun n => (h n).first b]
    exact tendsto_const_nhds
  · simpa only [liftE,mul_pow] using hj.int
  · have hlim := hk.mass hi hj
    simp only [comp_apply,mass2,liftE,mul_pow] at hlim
    apply tendsto_nhds_unique hlim
    simp only [root,fun n x => Real.sq_sqrt ((h n).pos x),fun n => (h n).energy]
    exact tendsto_const_nhds

lemma Strong2.replace {u : ℕ → Vel d → ℝ} {z : Vel d → ℝ} (h : Strong2 u v)
    (he : v =ᵐ[volume] z) : Strong2 u z := by
  apply (show Tendsto _ _ _ from h).congr'
  filter_upwards with n
  apply integral_congr_ae
  filter_upwards [he] with x hx
  simp only [Pi.sub_apply,hx]

theorem root_to_M (h : ∀ n, Gas H₀ (f n)) (he : Tight2 (liftE ∘ root ∘ f))
    (hs : SpinClose (rootPair ∘ f)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Strong2 ((root ∘ f) ∘ φ) (root maxwell) := by
  have hd := (h 0).dim
  letI : NeZero d := ⟨by omega⟩
  obtain ⟨φ,hφ,v,hv,ht,_,hi⟩ := compact_density h hs
  have ht' : Strong2 (root ∘ (f ∘ φ)) v := ht
  have hn := normal_limit (fun n => h (φ n)) hv ht' (he.subseq hφ)
  have hc := nonlinear_equilibrium hd hn.massInt (fun x => sq_nonneg _) hn.mass hn.free hi
  obtain ⟨ψ,_,ha⟩ := ht'.ae (fun n => (h _).root_sq) hv
  refine ⟨φ,hφ,ht'.replace ?_⟩
  filter_upwards [hc,ha] with x hx hx'
  have hp : 0 ≤ v x := ge_of_tendsto' hx' (fun _ => sqrt_nonneg _)
  exact (Real.sqrt_sq hp).symm.trans (congrArg Real.sqrt hx)

end P23081.V3

