import SpinTransform
open MeasureTheory Real Set Filter
namespace P23081
variable {g : R3 → ℝ} {x y : R3}

open Topology
variable {X : Type} [NormedAddCommGroup X] [MeasureSpace X] [BorelSpace X]
    [IsFiniteMeasureOnCompacts (volume : Measure X)]
    {S : Set X} {f h : ℕ → X → ℝ} {u v : X → ℝ}

theorem MeanLimit.sub (h1 : MeanLimit S f u) (h2 : MeanLimit S h v)
    (hs : IsCompact S) (hf : ∀ n, Continuous (f n)) (hh : ∀ n, Continuous (h n))
    (hu : Continuous u) (hv : Continuous v) :
    MeanLimit S (fun n x => f n x - h n x) (fun x => u x-v x) := by
  have ht := (Tendsto.add h1 h2).const_mul 2
  rw [add_zero,mul_zero] at ht
  apply squeeze_zero (fun n => integral_nonneg (fun _ => sq_nonneg _)) _ ht
  intro n
  have ha := (((hf n).sub hu).pow 2).continuousOn.integrableOn_compact (μ := volume) hs
  have hb := (((hh n).sub hv).pow 2).continuousOn.integrableOn_compact (μ := volume) hs
  rw [← integral_add ha hb,← integral_const_mul]
  apply integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
    ((ha.add hb).const_mul 2)
  filter_upwards with x
  change (f n x-h n x-(u x-v x))^2 ≤ 2*((f n x-u x)^2+(h n x-v x)^2)
  nlinarith [sq_nonneg (f n x-u x+(h n x-v x))]

theorem MeanLimit.transform {S : Set SpinDomain} {g : ℕ → SpinDomain → ℝ}
    {w : SpinDomain → ℝ} (D : SpinDomain →ₗ[ℝ] SpinDomain) (hd : Function.Injective D)
    (hs : IsCompact S) (hg : ∀ n, Continuous (g n)) (hw : Continuous w)
    (h : MeanLimit (D '' S) g w) :
    MeanLimit S (fun n p => g n (D p)) (fun p => w (D p)) := by
  have ht := Tendsto.const_mul |(LinearMap.det D)⁻¹| h
  rw [mul_zero] at ht
  unfold MeanLimit
  apply ht.congr
  intro n
  exact (spinTransform D hd hs (((hg n).sub hw).pow 2)).symm
end P23081
