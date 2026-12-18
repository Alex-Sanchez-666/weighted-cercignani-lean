import ContinuousFlight
import CloudStatement
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {g : GasField} {T e : ℝ} {h : R3 → ℝ}

def onFlight (T : ℝ) (g : GasField) (p : CloudDomain T) := g p.1.val p.2.1 p.2.2

lemma iter_cont (ht : GasTime T) (hp : GasProfile h) (he : ∀ v, |e*h v| ≤ 1/2) (n : ℕ) :
    Continuous (onFlight T (gasIter h e T n)) := by
  induction n with
  | zero =>
    rw [gasIter]
    exact continuous_const
  | succ n ih =>
    have hs : SliceCont (gasPlus (gasIter h e T n)) T := by
      intro t hu
      have hi : Continuous (fun z : R3 × R3 => ((⟨t,hu⟩,z) : CloudDomain T)) :=
        continuous_const.prodMk continuous_id
      exact (ih.comp hi).max continuous_const
    have hv := flight_continuous (gasIterControl ht hp.smooth.continuous.measurable he n).plus
      ht.small hs
    have hi : Continuous fun p : CloudDomain T => initialCloud h e (back p.1.val 0 p.2.1 p.2.2) p.2.2 := by
      have hh := hp.smooth.continuous
      unfold initialCloud P23081.perturb freeCloud back P23081.M P23081.gaussian
      fun_prop
    rw [gasIter]
    have heq : onFlight T (gasStep h e T (gasIter h e T n)) =
        fun p : CloudDomain T => initialCloud h e (back p.1.val 0 p.2.1 p.2.2) p.2.2 +
          duhamel (gasPlus (gasIter h e T n)) (gasPlus (gasIter h e T n)) p.1.val p.2.1 p.2.2 :=
      funext fun p => by rw [onFlight,gasStep,if_pos p.1.property]
    rw [heq]
    exact hi.add hv

end P23081.V3

