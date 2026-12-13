import SnapshotKL
open MeasureTheory Real Set Filter Topology
namespace P23081
variable {h : R3 → ℝ} {T e A B d t r c C : ℝ} {f : GasField}

open InformationTheory
variable {P Q μ : Measure Cloud} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

def Descends (w : Cloud → ENNReal) := ∀ z u, forgetLabels z = forgetLabels u → w z = w u

theorem Descends.factor {w : Cloud → ENNReal} (hd : Descends w) (hm : Measurable w) :
    ∃ v : Snapshot → ENNReal, Measurable v ∧ w = v ∘ forgetLabels := by
  classical
  let v := fun y : Snapshot => if h : ∃ z, forgetLabels z = y then w h.choose else 0
  have hv : w = v ∘ forgetLabels := by
    funext z
    have he : ∃ u, forgetLabels u = forgetLabels z := ⟨z,rfl⟩
    simp only [Function.comp_apply,v,dif_pos he]
    exact hd _ _ he.choose_spec.symm
  refine ⟨v,?_,hv⟩
  intro s hs
  apply MeasurableSpace.map_def.mpr
  rw [← preimage_comp,← hv]
  exact hm hs

theorem sufficientKL {p q : Cloud → ENNReal} (hp : Measurable p) (hq : Measurable q)
    (hd : Descends p) (he : Descends q) (hP : P = μ.withDensity p) (hQ : Q = μ.withDensity q) :
    klDiv (P.map forgetLabels) (Q.map forgetLabels) = klDiv P Q := by
  by_cases ha : P.map forgetLabels ≪ Q.map forgetLabels
  · obtain ⟨b,hb,eq⟩ := he.factor hq
    have hn : ∀ᵐ x ∂Q, q x ≠ 0 := by
      rw [hQ,ae_withDensity_iff hq]; exact Eventually.of_forall fun _ hx => hx
    have hn' : ∀ᵐ y ∂Q.map forgetLabels, b y ≠ 0 :=
      (ae_map_iff forgetMeas.aemeasurable (hb (measurableSet_singleton 0).compl)).mpr (by rwa [eq] at hn)
    have ht : ∀ᵐ z ∂P, q z ≠ 0 := by
      rw [eq]; exact ae_of_ae_map forgetMeas.aemeasurable (ha.ae_le hn')
    rw [hP,ae_withDensity_iff hp] at ht
    have hf : (∫⁻ z, q z ∂μ) ≠ ⊤ := by
      have hh := measure_ne_top Q univ
      rwa [hQ,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at hh
    have hs : Descends (p/q) := fun z u hz => by simp only [Pi.div_apply,hd z u hz,he z u hz]
    obtain ⟨v,hv,ev⟩ := hs.factor (hp.div hq)
    apply factorKL hv
    rw [← ev,hP,hQ,← withDensity_mul _ hq (show Measurable (p/q) from hp.div hq)]
    apply withDensity_congr_ae
    filter_upwards [ht,ae_lt_top hq hf] with z hz hh
    simp only [Pi.mul_apply,Pi.div_apply]
    by_cases h : p z = 0
    · simp [h]
    exact (ENNReal.mul_div_cancel (hz h) hh.ne).symm
  rw [klDiv_of_not_ac ha,klDiv_of_not_ac (show ¬P ≪ Q from fun h => ha (h.map forgetMeas))]
end P23081
