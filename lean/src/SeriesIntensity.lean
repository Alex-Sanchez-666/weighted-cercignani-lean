import PhysicalSeries
import OrderedTest
open MeasureTheory Set Filter
namespace P23081

def onePick (n : ℕ) : (Fin 1 ↪ Fin n) ≃ Fin n where
  toFun i := i 0
  invFun j := ⟨fun _ => j,fun _ _ _ => Subsingleton.elim _ _⟩
  left_inv i := by apply Function.Embedding.ext; intro k; exact congrArg i (Subsingleton.elim 0 k)
  right_inv _ := rfl

theorem oneStat (d : ℝ) (a : GasState → ℝ) :
    tupleStat d (fun x : GasTuple 1 => a (x 0)) = fun z => d^2 * particleSum a z := by
  funext z
  rw [tupleStat,pow_one,particleSum]
  exact congrArg (fun r : ℝ => d^2*r)
    (Equiv.sum_comp (onePick z.1) (fun i => a (z.2.1 i,z.2.2 i)))

theorem OrderedDensity.first {P : Measure Cloud} {p : GasTuple 1 → ℝ} {d : ℝ}
    (ho : OrderedDensity P d p) (hp : Measurable p) (hd : 0 < d) :
    FirstIntensity d P (fun y => p (fun _ => y)) := by
  intro a ha hi
  let e := MeasurableEquiv.funUnique (Fin 1) GasState
  have he : MeasurePreserving e := volume_preserving_funUnique _ _
  let g := fun y : GasState => p (fun _ => y)*a y
  have hh : g ∘ e = fun x : GasTuple 1 => p x*a (x 0) := by
    funext x
    have hx : (fun _ : Fin 1 => x 0) = x := funext fun i => congrArg x (Subsingleton.elim 0 i)
    change p (fun _ => x 0)*a (x 0) = _
    rw [hx]
  have hj : Integrable (g ∘ e) := (he.integrable_comp_emb e.measurableEmbedding).mpr hi
  have hk : (∫ x, (g ∘ e) x) = ∫ y, g y := he.integral_comp e.measurableEmbedding g
  rw [hh] at hj hk
  obtain ⟨hu,hv⟩ := ho.test hp (ha.comp (measurable_pi_apply (0 : Fin 1))) hj
  change Integrable (tupleStat d (fun x : GasTuple 1 => a (x 0))) P at hu
  change (∫ z, tupleStat d (fun x : GasTuple 1 => a (x 0)) z ∂P) = _ at hv
  rw [oneStat] at hu hv
  rw [integral_const_mul] at hv
  refine ⟨?_,hv.trans hk⟩
  have hz := hu.const_mul (d^2)⁻¹
  simpa only [← mul_assoc,inv_mul_cancel₀ (by positivity : d^2 ≠ 0),one_mul] using hz
end P23081
