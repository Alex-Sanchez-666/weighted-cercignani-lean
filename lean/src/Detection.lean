import MeanSquare
open MeasureTheory Set Real Filter Topology
namespace P23081
variable {X : Type*} [MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P]

theorem missBound {Y : X → ℝ} {m ε B : ℝ} (hε : 0 < ε) (hm : ε/2 ≤ m)
    (hi : Integrable (fun x => (Y x-m)^2) P)
    (he : (∫ x, (Y x-m)^2 ∂P) ≤ B) :
    P.real {x | Y x ≤ ε/4} ≤ 16*B/ε^2 := by
  have h : {x | Y x ≤ ε/4} ⊆ {x | (ε/4)^2 ≤ (Y x-m)^2} := by
    intro x hx
    change Y x ≤ ε/4 at hx
    change (ε/4)^2 ≤ (Y x-m)^2
    nlinarith [show 0 ≤ m - Y x - ε/4 by linarith]
  have hb := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall (fun x => sq_nonneg (Y x-m))) hi ((ε/4)^2)
  have ht := (mul_le_mul_of_nonneg_left (measureReal_mono (μ := P) h)
    (sq_nonneg (ε/4))).trans (hb.trans he)
  apply (le_div_iff₀ (by positivity : 0 < ε^2)).mpr
  linarith

theorem signalPair {Y Z : X → ℝ} {ε B : ℝ}
    (hy : P.real {x | Y x ≤ ε/4} ≤ B)
    (hz : P.real {x | Z x ≤ ε/4} ≤ B) :
    P.real {x | ¬ (ε/4 < Y x ∧ ε/4 < Z x)} ≤ 2*B := by
  have h : {x | ¬ (ε/4 < Y x ∧ ε/4 < Z x)} ⊆ {x | Y x ≤ ε/4} ∪ {x | Z x ≤ ε/4} := by
    intro x hx
    by_cases ht : ε/4 < Y x
    · exact Or.inr (le_of_not_gt (fun h => hx ⟨ht,h⟩))
    exact Or.inl (le_of_not_gt ht)
  exact (measureReal_mono h).trans ((measureReal_union_le _ _).trans (by linarith))

theorem detectFour {Y Z U V : X → ℝ} {ε B : ℝ}
    (hy : P.real {x | Y x ≤ ε/4} ≤ B) (hz : P.real {x | Z x ≤ ε/4} ≤ B)
    (hu : P.real {x | U x ≤ ε/4} ≤ B) (hv : P.real {x | V x ≤ ε/4} ≤ B) :
    1-4*B ≤ P.real {x | (ε/4 < Y x ∧ ε/4 < Z x) ∧ (ε/4 < U x ∧ ε/4 < V x)} := by
  let A := {x | ε/4 < Y x ∧ ε/4 < Z x}
  let C := {x | ε/4 < U x ∧ ε/4 < V x}
  have ha : P.real Aᶜ ≤ 2*B := signalPair hy hz
  have hc : P.real Cᶜ ≤ 2*B := signalPair hu hv
  have hb : P.real (A ∩ C)ᶜ ≤ 4*B := by
    rw [compl_inter]
    exact (measureReal_union_le _ _).trans (by linarith)
  have ht := measureReal_union_le (μ := P) (A ∩ C) (A ∩ C)ᶜ
  rw [union_compl_self,measureReal_univ_eq_one] at ht
  change 1-4*B ≤ P.real (A ∩ C)
  linarith

theorem detectionLimit {ι : Type*} {l : Filter ι} {P : ι → Measure X}
    [∀ i, IsProbabilityMeasure (P i)] {A : ι → Set X} {B : ι → ℝ}
    (hB : Tendsto B l (𝓝 0)) (h : ∀ᶠ i in l, 1-4*B i ≤ (P i).real (A i)) :
    Tendsto (fun i => (P i).real (A i)) l (𝓝 1) := by
  have he : Tendsto (fun i => 1-4*B i) l (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub (hB.const_mul 4)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' he tendsto_const_nhds h
    (Eventually.of_forall fun _ => measureReal_le_one)
end P23081
