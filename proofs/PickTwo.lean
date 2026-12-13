import PickError
open MeasureTheory Real Set Filter
namespace P23081
variable {h : R3 → ℝ} {T e A B d θ : ℝ} {f : GasField}

theorem CloudWindow.firstL1 (hw : CloudWindow h T e A B f) (hp : GasProfile h)
    (hd : d ∈ Ioc 0 1) :
    (∫ z, |firstProfile f d z - gasSection f 0 z|) ≤ excludedCoeff*d := by
  have ht : (0:ℝ) ∈ Icc 0 T := left_mem_Icc.mpr hw.time.pos.le
  have hu (z : GasState) : firstProfile f d z ≤ gasSection f 0 z :=
    mul_le_of_le_one_right (hw.mild.nonneg 0 ht _ _) (scaledInsertion hd.1 z.1).2
  simp_rw [fun z => abs_sub_comm (firstProfile f d z) (gasSection f 0 z),
    fun z => abs_of_nonneg (sub_nonneg.mpr (hu z))]
  rw [integral_sub (hw.sectionInt ht) (hw.initialThin hp hd).1,hw.initialMass hp]
  linarith [(hw.initialThin hp hd).2.1.1]

theorem CloudWindow.initialTwoCorrelations (hw : CloudWindow h T e A B f) (hp : GasProfile h)
    (hd : d ∈ Ioc 0 (1/8)) (hq : θ ≤ 1) :
    TwoCorrelations (initialEnsemble h e d) f 0 d θ := by
  have hu : d ∈ Ioc 0 1 := ⟨hd.1,by linarith [hd.2]⟩
  obtain ⟨p,ho,hm,_,hb,_⟩ := hw.initialCorrelationError hp hd.1 2
  refine ⟨firstProfile f d,p,hw.initialIntensity hp hd.1 (initialSmall hu),
    (hw.initialThin hp hu).1,ho,hm,?_⟩
  have he : d ≤ d^θ := by simpa using Real.rpow_le_rpow_of_exponent_ge hd.1 hu.2 hq
  norm_num at hb
  nlinarith [hw.firstL1 hp hu,mul_le_mul_of_nonneg_right excludedSmall hd.1.le,
    mul_le_mul_of_nonneg_right hd.2 hd.1.le]
end P23081
