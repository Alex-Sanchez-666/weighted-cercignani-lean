import NestedExtraction
open MeasureTheory Real Set Filter
namespace P23081
variable {g : R3 → ℝ} {x y : R3}

open Topology Metric
variable {X : Type} [NormedAddCommGroup X] [MeasureSpace X] [BorelSpace X]
    [IsFiniteMeasureOnCompacts (volume : Measure X)]
    {S U : Set X} {f : ℕ → X → ℝ} {u v : X → ℝ}

def MeanLimit (S : Set X) (f : ℕ → X → ℝ) (u : X → ℝ) :=
  Tendsto (fun n => ∫ x in S, (f n x-u x)^2) atTop (𝓝 0)

theorem MeanLimit.shrink (h : MeanLimit S f u) (hs : IsCompact S)
    (hf : ∀ n, Continuous (f n)) (hu : Continuous u) (hh : U ⊆ S) :
    MeanLimit U f u := by
  apply squeeze_zero (fun n => integral_nonneg (fun _ => sq_nonneg _)) _ h
  intro n
  exact setIntegral_mono_set ((((hf n).sub hu).pow 2).continuousOn.integrableOn_compact hs)
    (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall fun _ hx => hh hx)

theorem MeanLimit.unique [Measure.IsOpenPosMeasure (volume : Measure X)]
    (h : MeanLimit S f u) (h' : MeanLimit S f v) (hs : IsCompact S)
    (hf : ∀ n, Continuous (f n)) (hu : Continuous u) (hv : Continuous v)
    (ho : IsOpen U) (hi : U ⊆ S) : EqOn u v U := by
  have hz : (∫ x in S, (u x-v x)^2) ≤ 0 := by
    have ht := (Tendsto.add h h').const_mul 2
    rw [add_zero,mul_zero] at ht
    apply le_of_tendsto_of_tendsto tendsto_const_nhds ht
    filter_upwards with n
    have h1 := (((hf n).sub hu).pow 2).continuousOn.integrableOn_compact (μ := volume) hs
    have h2 := (((hf n).sub hv).pow 2).continuousOn.integrableOn_compact (μ := volume) hs
    rw [← integral_add h1 h2,← integral_const_mul]
    apply integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
      ((h1.add h2).const_mul 2)
    filter_upwards with x
    change (u x-v x)^2 ≤ 2*((f n x-u x)^2+(f n x-v x)^2)
    nlinarith [sq_nonneg (2*f n x-u x-v x)]
  have hh := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg (u x-v x))
    (((hu.sub hv).pow 2).continuousOn.integrableOn_compact (μ := volume) hs)).mp
    (le_antisymm hz (integral_nonneg fun _ => sq_nonneg _))
  apply Measure.eqOn_open_of_ae_eq (μ := volume) _ ho hu.continuousOn hv.continuousOn
  filter_upwards [ae_mono (Measure.restrict_mono hi le_rfl) hh] with x hx
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hx)
end P23081
