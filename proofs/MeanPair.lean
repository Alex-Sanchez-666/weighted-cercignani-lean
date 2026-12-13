import MeanAlgebra
open MeasureTheory Real Set Filter
namespace P23081
variable {g : R3 → ℝ} {x y : R3}

open Topology
variable {f : ℕ → R3 → ℝ} {u : R3 → ℝ}

theorem meanPair (hf : ∀ n, Continuous (f n)) (hu : Continuous u)
    (h : ∀ S, IsCompact S → MeanLimit S f u) {S : Set SpinDomain} (hs : IsCompact S) :
    MeanLimit S (fun n p => f n p.1) (fun p => u p.1) ∧
      MeanLimit S (fun n p => f n p.2) (fun p => u p.2) := by
  let V := Prod.fst '' S
  let W := Prod.snd '' S
  have hv : IsCompact V := hs.image continuous_fst
  have hw : IsCompact W := hs.image continuous_snd
  have hsub : S ⊆ V ×ˢ W := fun p hp => ⟨⟨p,hp,rfl⟩,⟨p,hp,rfl⟩⟩
  have h1 := Tendsto.const_mul (volume.real W) (h V hv)
  have h2 := Tendsto.const_mul (volume.real V) (h W hw)
  rw [mul_zero] at h1 h2
  constructor
  · refine MeanLimit.shrink ?_ (hv.prod hw) (fun n => (hf n).comp continuous_fst)
      (hu.comp continuous_fst) hsub
    unfold MeanLimit
    apply h1.congr
    intro n
    change _ = ∫ p in V ×ˢ W, (f n p.1-u p.1)^2 ∂(volume : Measure R3).prod volume
    rw [← Measure.prod_restrict,integral_fun_fst (fun x => (f n x-u x)^2),smul_eq_mul,Measure.real,Measure.real,
      Measure.restrict_apply_univ]
  refine MeanLimit.shrink ?_ (hv.prod hw) (fun n => (hf n).comp continuous_snd)
    (hu.comp continuous_snd) hsub
  unfold MeanLimit
  apply h2.congr
  intro n
  change _ = ∫ p in V ×ˢ W, (f n p.2-u p.2)^2 ∂(volume : Measure R3).prod volume
  rw [← Measure.prod_restrict,integral_fun_snd (fun x => (f n x-u x)^2),smul_eq_mul,Measure.real,Measure.real,
    Measure.restrict_apply_univ]
end P23081
