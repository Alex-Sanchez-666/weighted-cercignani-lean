import ScalePhysical
open MeasureTheory Real Set Filter
open scoped Classical
namespace P23081
variable {s : ℕ} {d t M : ℝ} {p q : TreeField}
variable {x : GasTuple s} {Y : ℝ → GasTuple s} {L : Set (GasTuple s)} {i : Fin s} {w : R3}
variable {h : R3 → ℝ} {T e A B : ℝ} {f : GasField}

variable {v n : R3} {r : ℝ}
variable {l c U E : ℝ} {y : GasTuple s}
variable {a b u : ℝ}
variable {η ρ R K D H : ℝ} {S : Set (R3 × R3)}
variable {N k : ℕ}
open Metric
variable {z : ℝ}

theorem OrderedDensity.unique {P : Measure Cloud} {p q : GasTuple s → ℝ}
    (hp : OrderedDensity P d p) (hq : OrderedDensity P d q) : p =ᵐ[volume] q := by
  apply Integrable.ae_eq_of_forall_setIntegral_eq _ _ hp.int hq.int
  intro E hE _
  rw [← densityEvent hp.nonneg hp.int hE,← densityEvent hq.nonneg hq.int hE,← hp.law,← hq.law]

theorem CloudWindow.physicalZero (hw : CloudWindow h T e A B f) (hp : GasProfile h)
    (hd : 0 < d) (s : ℕ) :
    (∫ x : GasTuple s, |physicalSeries f d 0 x - tupleDensity f 0 x|) ≤
      s*excludedCoeff*d + (s:ℝ)^2*d^2 := by
  obtain ⟨p,ho,_,_,_,hi⟩ := hw.initialCorrelationError hp hd s
  have hh := (hw.physicalDensity hp hd (le_refl 0) s).2
  rw [show (fun z => evolve d z 0) = id from funext (evolveZero d),Measure.map_id] at hh
  refine le_trans (le_of_eq (integral_congr_ae ?_)) hi
  filter_upwards [hh.unique ho] with x hx
  simp only [hx]

theorem scaleInitial (hz : z ∈ Ioc 0 ((1/1024:ℝ)^2))
    (hc : (excludedCoeff+1)*z ≤ 1) (hs : (s:ℝ) ≤ |log (z^128)|) :
    s*excludedCoeff*z^128 + (s:ℝ)^2*(z^128)^2 ≤ z := by
  have h := hz.1
  have h1 : z ≤ 1 := by linarith [hz.2]
  have hk : (s:ℝ) ≤ scaleDepth (z^128) := hs.trans (Nat.le_ceil _)
  have hn : (s:ℝ) ≤ z⁻¹ := le_trans (by push_cast; linarith) (scaleDepthBound hz)
  have := excludedPos
  calc
    _ ≤ z⁻¹*excludedCoeff*z^128 + (z⁻¹)^2*(z^128)^2 := by gcongr
    _ = excludedCoeff*z^127 + z^254 := by field_simp
    _ ≤ excludedCoeff*z^2 + z^2 := by
      have h2 := pow_le_pow_of_le_one h.le h1 (by decide : 2 ≤ 127)
      have h3 := pow_le_pow_of_le_one h.le h1 (by decide : 2 ≤ 254)
      gcongr
    _ ≤ z := by linarith [mul_le_mul_of_nonneg_right hc h.le]
end P23081
