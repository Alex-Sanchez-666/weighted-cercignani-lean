import SpectralProof
import RadialFailure
import Threshold
open MeasureTheory Real Set Filter
namespace P23081
variable {g : R3 → ℝ} {x y : R3}

variable {K : Kernel} {q ν m L : ℝ}
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {A : ℝ → V}

theorem ratioSphere (K : Kernel) {p : R3 → ℝ} (hp : RatioClass m L p) :
    sphereD K (fun x => M x*p x) = D K (fun x => M x*p x) :=
  sphereDEq K ((show Measurable M by unfold M gaussian; fun_prop).mul hp.smooth.continuous.measurable)

theorem paperThreshold (hk : PaperRegime K ν) (hm : 0 < m) (hm' : m < 1) (hl : 1 < L) :
    (∃ c : ℝ, 0 < c ∧ ∀ p, RatioClass m L p → Physical p →
      c * E q p ≤ sphereD K (fun x => M x*p x)) ↔ q ≤ K.γ + ν := by
  rw [← physicalThreshold hk.growth.1 hk.growth.2 hk.coercive hm hm' hl]
  constructor
  · rintro ⟨c,hc,h⟩
    exact ⟨c,hc,fun p hp hv => (h p hp hv).trans_eq (ratioSphere K hp)⟩
  rintro ⟨c,hc,h⟩
  exact ⟨c,hc,fun p hp hv => (h p hp hv).trans_eq (ratioSphere K hp).symm⟩

theorem paperProfiles (hk : PaperRegime K ν) (hm : 0 < m) (hm' : m < 1) (hl : 1 < L)
    (hA : ContinuousOn A (Ioi 0)) :
    (∃ c : ℝ, 0 < c ∧ ∀ p, RatioClass m L p → Physical p → Matches (profiles A) p →
      c*E q p ≤ sphereD K (fun x => M x*p x)) ↔ q ≤ K.γ + ν := by
  rw [← profileThreshold hk.growth.1 hk.growth.2 hk.coercive hm hm' hl hA]
  constructor
  · rintro ⟨c,hc,h⟩
    exact ⟨c,hc,fun p hp hv he => (h p hp hv he).trans_eq (ratioSphere K hp)⟩
  rintro ⟨c,hc,h⟩
  exact ⟨c,hc,fun p hp hv he => (h p hp hv he).trans_eq (ratioSphere K hp).symm⟩

theorem paperRadialFailure (hk : PaperRegime K ν) (hm : 0 < m) (hm' : m < 1) (hl : 1 < L)
    (hA : ContinuousOn A (Ioi 0)) (hq : K.γ+ν < q) {c : ℝ} (hc : 0 < c) :
    ∃ p, RatioClass m L p ∧ Physical p ∧ Matches (profiles A) p ∧
      (∀ x y : R3, ‖x‖ = ‖y‖ → p x = p y) ∧
      sphereD K (fun x => M x*p x) < c*E q p := by
  obtain ⟨p,hp,hv,he,hr,hf⟩ := radialFailure hk.growth.1 hk.growth.2 hq hm hm' hl hA hc
  exact ⟨p,hp,hv,he,hr,(ratioSphere K hp).trans_lt hf⟩

theorem paperClassification (hk : PaperRegime K ν) (hm : 0 < m) (hm' : m < 1) (hl : 1 < L)
    (hA : AnalyticOnNhd ℝ A (Ioi 0))
    (mass : represented A (fun _ => 1)) (kin : represented A (fun r => r^2)) :
    (∃ c : ℝ, 0 < c ∧ ∀ p, RatioClass m L p → Physical p → Matches (profiles A) p →
      c*raw q p ≤ sphereD K (fun x => M x*p x)) ↔ represented A (powerW q) ∧ q ≤ K.γ + ν := by
  rw [← rawThreshold hk.growth.1 hk.growth.2 hk.coercive hm hm' hl hA mass kin]
  constructor
  · rintro ⟨c,hc,h⟩
    exact ⟨c,hc,fun p hp hv he => (h p hp hv he).trans_eq (ratioSphere K hp)⟩
  rintro ⟨c,hc,h⟩
  exact ⟨c,hc,fun p hp hv he => (h p hp hv he).trans_eq (ratioSphere K hp).symm⟩
end P23081
