import SecantBounds
open MeasureTheory Real Set Filter Topology
namespace P23081
theorem entropyChain {T : ℝ} {f g : ℝ → ℝ} (hT : 0 ≤ T) (hi : IntegrableOn g (Ioc 0 T))
    (hf : ∀ x ∈ Icc 0 T, f x = f 0 + primitive g x)
    (hp : ∀ x ∈ Icc 0 T, 0 < f x) :
    IntegrableOn (fun t => (1+log (f t))*g t) (Ioc 0 T) ∧
    f T*log (f T) - f 0*log (f 0) = ∫ t in Ioc 0 T, (1+log (f t))*g t := by
  let D := fun t => 1+log (f t)
  let Φ := fun t => f t*log (f t)
  have hc : ContinuousOn f (Icc 0 T) :=
    (continuousOn_const.add (primitiveContinuous hT hi)).congr hf
  have hd : ContinuousOn D (Icc 0 T) :=
    continuousOn_const.add (hc.log fun x hx => (hp x hx).ne')
  have hj := IntegrableOn.continuousOn_mul_of_subset hd hi isCompact_Icc measurableSet_Ioc Ioc_subset_Icc_self
  refine ⟨hj,?_⟩
  let E := Φ T-Φ 0-primitive (fun t => D t*g t) T
  let V := primitive (fun t => |g t|) T
  have hv : 0 ≤ V := integral_nonneg fun _ => abs_nonneg _
  have bound (ε : ℝ) (he : 0 < ε) : |E| ≤ ε*V := by
    obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous hd) ε he
    have hs := shortSteps hT hδ (F := fun x => Φ x-primitive (fun t => D t*g t) x)
      (H := fun x => ε*primitive (fun t => |g t|) x) (fun a b ha hab hb hx =>
        secantVariation (Φ := Φ) hi hj hf hu ha hab hb hx
          (entropySecant (hp a ⟨ha,hab.trans hb⟩) (hp b ⟨ha.trans hab,hb⟩)))
    simpa only [primitiveZero,sub_zero,mul_zero,E,V,sub_right_comm] using hs
  suffices E = 0 from sub_eq_zero.mp this
  by_contra h
  have he := abs_pos.mpr h
  have hx := bound (|E|/(V+1)) (by positivity)
  have hy : |E|/(V+1)*V < |E| := by
    rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
    linarith
  linarith
end P23081
