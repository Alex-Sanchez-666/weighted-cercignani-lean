import InitialIntensity
import ThinnedEntropy
open MeasureTheory Real Set Filter
namespace P23081

theorem excludedSmall : excludedCoeff ≤ 1/2 := by
  have he : excludedCoeff = √(2/π)/3 := by
    unfold excludedCoeff
    field_simp
  rw [he]
  have hh := Real.sin_le (show 0 ≤ π/2 by positivity)
  rw [Real.sin_pi_div_two] at hh
  have hs : √(2/π) ≤ 1 := by
    rw [Real.sqrt_le_iff]
    exact ⟨zero_le_one,(div_le_iff₀ pi_pos).mpr (by linarith)⟩
  linarith

theorem initialSmall {d : ℝ} (hd : d ∈ Ioc 0 1) : excludedCoeff*d ≤ 1/2 :=
  (mul_le_mul_of_nonneg_right excludedSmall hd.1.le).trans (by linarith [hd.2])

variable {h : R3 → ℝ} {T e A B d θ : ℝ} {f : GasField}

theorem CloudWindow.initialThin (hw : CloudWindow h T e A B f) (hp : GasProfile h)
    (hd : d ∈ Ioc 0 1) :
    let p := firstProfile f d
    let m := ∫ x, p x
    let P := densityLaw volume (fun x => p x/m)
    let Q := densityLaw volume (gasSection f 0)
    Integrable p ∧ m ∈ Icc (1-excludedCoeff*d) 1 ∧ IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧
    P ≪ Q ∧ Integrable (logRN P Q) P ∧ infoIntegral P Q ≤ 2*(excludedCoeff*d)^2 := by
  have hz : (0:ℝ) ∈ Icc 0 T := left_mem_Icc.mpr hw.time.pos.le
  exact thinnedInformation (b := gasSection f 0) (r := fun z => insertionChance (d^2)⁻¹ d z.1)
    (fun z => hw.mild.strictPos hw.time hw.small hz _ _) (hw.mild.sectionMeas 0) (hw.sectionInt hz)
    (hw.initialMass hp) ((insertionMeas (by have := hd.1; positivity) d).comp measurable_fst)
    (initialSmall hd) (fun z => scaledInsertion hd.1 z.1)

theorem CloudWindow.initialReadout (hw : CloudWindow h T e A B f) (hp : GasProfile h)
    (hd : d ∈ Ioc 0 1) (hq : θ ∈ Ioc 0 1) :
    ReadoutApproximation f 0 (d^θ) (firstProfile f d) := by
  have hz : (0:ℝ) ∈ Icc 0 T := left_mem_Icc.mpr hw.time.pos.le
  have hn (z) := (hw.firstPos hd.1 (initialSmall hd) z).le
  have hl (z) : firstProfile f d z ≤ gasSection f 0 z :=
    mul_le_of_le_one_right (hw.mild.nonneg 0 hz _ _) (scaledInsertion hd.1 z.1).2
  have hb (z) : 0 ≤ gasWeight 0 z := zero_le_one.trans (weightOne 0 z)
  have hm (z) := mul_le_mul_of_nonneg_left (hl z) (hb z)
  have hi : Integrable (fun z => gasWeight 0 z * firstProfile f d z) :=
    (hw.weightInt hz).mono' ((weightMeas 0).mul (hw.firstMeas hd.1)).aestronglyMeasurable
      (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hb z) (hn z))]
        exact hm z)
  obtain ⟨hj,hx,_⟩ := hw.initialThin hp hd
  refine ⟨hw.firstMeas hd.1,Eventually.of_forall hn,hi,integral_mono hi (hw.weightInt hz) hm,
    (hj.sub (hw.sectionInt hz)).abs,?_⟩
  simp_rw [abs_of_nonpos (sub_nonpos.mpr (hl _)),neg_sub]
  rw [integral_sub (hw.sectionInt hz) hj,hw.initialMass hp]
  have he : d ≤ d^θ := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hd.1 hd.2 hq.2
  linarith [hx.1,mul_le_mul_of_nonneg_right excludedSmall hd.1.le,hd.1]
end P23081
