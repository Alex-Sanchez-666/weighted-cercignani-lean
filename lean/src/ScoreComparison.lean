import ScoreNoise
open MeasureTheory Real Set Filter Topology
namespace P23081
variable {h : R3 → ℝ} {T e A B d t r c C : ℝ} {f : GasField}

def compared (h : R3 → ℝ) (f : GasField) (e d T c C : ℝ) : Set Cloud :=
  {z | ∀ a, a = slowScore ∨ a = fastScore →
    informationRise h f e d T ∈ Icc (c*(speedReading a d T z)^2) (C*(speedReading a d T z)^2)}

theorem CloudWindow.comparison (hw : CloudWindow h T e A B f) (he : 0 < e)
    (hc : 0 < c) (hC : 0 < C) (hb : gasBudget f T ∈ Icc (c*e^2) (C*e^2))
    (hi : InformationBounds h f T e d)
    (hu : 2*logTestConst*bridgeScale d diameterPower ≤ c/2*e^2) :
    (compared h f e d T (c/8) (16*(C+c)))ᶜ ⊆ noisy f d T (1/4*e) := by
  intro z hz
  by_contra hn
  apply hz
  intro a ha
  have ht := right_mem_Icc.mpr hw.time.pos.le
  have ha' := abs_le.mp ((hi.2.2 T ht).trans hu)
  have hm := abs_lt.mp (lt_of_not_ge (fun h' => hn ⟨a,ha,h'⟩))
  unfold signalCurve at hm
  obtain ⟨hx,hy⟩ := hw.signals T ht a ha
  have hl : e/4 ≤ speedReading a d T z := by linarith
  have hr : speedReading a d T z ≤ 2*e := by linarith
  constructor
  · have h1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hr 2) hc.le
    linarith [hb.1]
  have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hl 2) (add_pos hC hc).le
  linarith [hb.2,mul_pos hc (sq_pos_of_pos he)]
end P23081
