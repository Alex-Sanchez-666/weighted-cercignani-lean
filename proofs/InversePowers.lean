import WeightedSigns
import SharpPaper
import Regimes
import SingleWeight
open MeasureTheory Real Set Filter Topology
namespace P23081
variable {h : R3 → ℝ} {T e A B d t r c C : ℝ} {f : GasField}

variable {k a b q : ℝ} {g : ℝ → ℝ}

noncomputable def potentialIndex (p : ℝ) := (p-3)/(p-1)

theorem inversePowerRange {p : ℝ} (hp : 2 < p) :
    (p > 3 → potentialIndex p ∈ Ioo (0:ℝ) 1) ∧
    (p < 3 → potentialIndex p ∈ Ioo (-1:ℝ) 0) ∧
    (potentialIndex p = 0 ↔ p = 3) ∧ potentialIndex 5 = 1/2 := by
  have ht : 0 < p-1 := by linarith
  unfold potentialIndex
  refine ⟨fun h => ⟨div_pos (by linarith) ht,(div_lt_iff₀ ht).mpr (by linarith)⟩,
    fun h => ⟨(lt_div_iff₀ ht).mpr (by linarith),(div_lt_iff₀ ht).mpr (by linarith)⟩,?_,by norm_num⟩
  simp [div_eq_zero_iff,ht.ne',sub_eq_zero]

theorem inversePowerFailure {p : ℝ} (hp : 2 < p) (hne : p ≠ 3) :
    let k := potentialIndex p
    ∃ g, SphereWitness k 1 1 g ∧ BothEnergies k g ∧
      SphereFailure g (k-2) 1 ∧ SphereFailure g k 1 ∧
      ∀ q ∈ ({k-2,k} : Set ℝ), ∀ K : Kernel,
        (∀ᶠ e in 𝓝[>] (0:ℝ), 0 < entropy3 g q e ∧ entropyChange g q e < 0 ∧
          0 < entropyChange g q (-e)) ∧
        Tendsto (fun e => sphereD K (density g (-e)) / entropyChange g q (-e)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  let k := potentialIndex p
  have h₀ : k ≠ 0 := mt (inversePowerRange hp).2.2.1.mp hne
  have hk : k < 1 := by unfold k potentialIndex; exact (div_lt_iff₀ (by linarith : 0 < p-1)).mpr (by linarith)
  obtain ⟨g,hg⟩ := allWeights k
  simp only [c₃,c₄,if_neg h₀,if_neg hk.ne,if_neg (by linarith : k ≠ 2),if_neg (by linarith : k ≠ 3)] at hg
  refine ⟨g,hg.fullSphere.1,hg.fullSphere.2,fun K => hg.sphereRatio K hg.2.2.2.2.1 (by norm_num) (by norm_num),
    fun K => hg.sphereRatio K hg.2.2.2.2.2.1 (by norm_num) (by norm_num),?_⟩
  intro q hq K
  exact hg.weightedSigns (c := 1) (by simpa [k] using hq) one_pos K

theorem borderlineControl {K : Kernel} {m L ν : ℝ} (hk : PaperRegime K ν)
    (h0 : K.γ+ν = 0) (hm : 0 < m) (hm' : m < 1) (hl : 1 < L) :
    ∃ c : ℝ, 0 < c ∧ ∀ p, RatioClass m L p → Physical p →
      raw 0 p = E 0 p ∧ c*raw 0 p ≤ sphereD K (fun x => M x*p x) := by
  obtain ⟨c,hc,hu⟩ := (paperThreshold hk hm hm' hl).mpr h0.ge
  refine ⟨c,hc,fun p hp hv => ?_⟩
  have he : raw 0 p = E 0 p := by
    have ht := hv (1,0,0)
    simp [mode] at ht
    simp [splitRaw hp 0,ht]
  exact ⟨he,he.symm ▸ hu p hp hv⟩
end P23081
