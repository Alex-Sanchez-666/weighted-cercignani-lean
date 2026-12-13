import DynamicBridge
import CountCost
import FewSamples
import Mathlib.InformationTheory.KullbackLeibler.Basic
open MeasureTheory Real Set Filter InformationTheory
namespace P23081

theorem infoKL {X : Type*} [MeasurableSpace X] {P Q : Measure X}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (ha : P ≪ Q) (hi : Integrable (logRN P Q) P) :
    klDiv P Q = ENNReal.ofReal (infoIntegral P Q) := by
  rw [klDiv_of_ac_of_integrable ha hi,measureReal_univ_eq_one,measureReal_univ_eq_one,add_sub_cancel_right]
  rfl

theorem countKL {d : ℝ} (hd : d ∈ Ioc 0 1) :
    klDiv (countLaw (d^2)⁻¹ d) (poissonLaw (d^2)⁻¹) ≤ ENNReal.ofReal countCostConst := by
  obtain ⟨hP,hQ,ha,hi,hb⟩ := countCostBound hd
  exact (infoKL ha hi).trans_le (ENNReal.ofReal_le_ofReal hb.2)

variable {h : R3 → ℝ} {T e A B d t L D δ θ : ℝ} {f : GasField}

theorem CloudWindow.firstMass (hw : CloudWindow h T e A B f) (hp : GasProfile h)
    (hd : d ∈ Ioc 0 1) :
    (∫ x, firstProfile f d x) = d^2*meanN (d^2)⁻¹ d := by
  haveI := hw.prepared hp
  have hh := (hw.initialIntensity hp hd.1 (initialSmall hd) (fun _ => 1) measurable_const
    (by simpa using (hw.initialThin hp hd).1)).2
  have eq : particleSum (fun _ => 1) = count := by
    funext z
    simp [particleSum,count]
  simp only [eq,mul_one] at hh
  exact hh.symm.trans (congrArg (fun x => d^2*x) (initialMean (preparation (perturb h e)) hd.1))

theorem CloudWindow.firstKL (hw : CloudWindow h T e A B f) (hp : GasProfile h)
    (hd : d ∈ Ioc 0 1) :
    let P := densityLaw volume (fun x => firstProfile f d x/(d^2*meanN (d^2)⁻¹ d))
    IsProbabilityMeasure P ∧
    klDiv P (profileLaw (gasSection f 0)) ≤ ENNReal.ofReal (2*(excludedCoeff*d)^2) := by
  rw [← hw.firstMass hp hd]
  obtain ⟨_,_,hP,hQ,ha,hi,hb⟩ := hw.initialThin hp hd
  exact ⟨hP,(infoKL ha hi).trans_le (ENNReal.ofReal_le_ofReal hb)⟩

theorem smallTupleKL {s : ℕ} {p : GasTuple s → ℝ}
    (hw : CloudWindow h T e A B f) (ht : t ∈ Icc 0 T)
    (hm : (∫ z, gasSection f t z) = 1) (hd : δ ∈ Ioc 0 1) (hq : θ ∈ Ioc 0 1)
    (hs : 1 ≤ s) (hs' : (s:ℝ) ≤ |log δ|) (hl : 1 ≤ L)
    (ha : TupleApproximation f t L (D*δ^θ) p) (hsmall : D*δ^θ ≤ 1/2) :
    klDiv (pooledTuple p) (sample (profileLaw (gasSection f t)) s) ≤
      ENNReal.ofReal (fewRate L D*bridgeScale δ θ) := by
  obtain ⟨_,hP,hQ,hac,hi,hb⟩ := smallTupleInformation hw ht hm hd hq hs hs' hl ha hsmall
  exact (infoKL hac hi).trans_le (ENNReal.ofReal_le_ofReal hb)
end P23081
