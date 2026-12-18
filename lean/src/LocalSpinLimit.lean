import SpinFamily
open MeasureTheory Real Set Filter
namespace P23081
variable {g : R3 → ℝ} {x y : R3}

open Topology
open scoped NNReal
variable {K : Kernel} {S : Set R3} {k : ℝ}

theorem localSpinLimit (hk : CutoffRegime K ∨ ∃ ν, GrazingRegime K ν)
    (hs : IsCompact S) {f : ℕ → R3 → ℝ} {a : ℕ → Coeff}
    (hl : ∀ n, ∃ C : ℝ≥0, LipschitzWith C (f n))
    (hf : ∀ n, EnergyUnit k (f n - mode (a n)))
    (hq : Tendsto (fun n => quadraticForm K (f n)) atTop (𝓝 0)) :
    ∃ u : R3 → ℝ, Continuous u ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n => ∫ x in S, ((f (φ n) - mode (a (φ n))) x - u x)^2) atTop (𝓝 0) := by
  obtain ⟨ρ,hρ,hd⟩ := partnerExists hs
  obtain ⟨B,hB,he⟩ := hρ.estimate hk hs hd
  obtain ⟨u,hu,φ,hφ,ht⟩ := spinFamily hρ hf
  refine ⟨u,hu,φ,hφ,tendsto_order.mpr ⟨fun b hb => Eventually.of_forall fun n =>
    hb.trans_le (integral_nonneg fun _ => sq_nonneg _),?_⟩⟩
  intro b hb
  have hm : 0 ≤ volume.real S := measureReal_nonneg
  let δ := √(b/(4*(volume.real S+1)))
  have hδ : 0 < δ := by unfold δ; positivity
  have hd' : 4*(volume.real S+1)*δ^2 = b := by
    unfold δ
    rw [sq_sqrt (by positivity),mul_div_cancel₀ _ (by positivity)]
  haveI : IsFiniteMeasure (volume.restrict S) := ⟨by
    rw [Measure.restrict_apply_univ]; exact hs.measure_lt_top⟩
  have hh := (hq.comp hφ.tendsto_atTop).const_mul B
  rw [mul_zero] at hh
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (ht S hs) δ hδ,
    hh.eventually (eventually_lt_nhds (by positivity : 0 < b/4))] with n hn hq'
  obtain ⟨C,hC⟩ := hl (φ n)
  let v := f (φ n) - mode (a (φ n))
  have hv : Continuous v := (hf (φ n)).1
  have hc : Continuous (spinApprox ρ v) := by
    have hi {A : VelocityMap} (ha : Mixes A) : Continuous (fun x => ha.average ρ v (x,0)) :=
      ((ha.equicontinuous hρ.cont hρ.compact hf).continuous (φ n)).comp
        (continuous_id.prodMk continuous_const)
    unfold spinApprox
    exact (((hi mixesPlusPlus).add (hi mixesMinusPlus)).add (hi mixesMinus)).sub
      (continuous_const.mul (hi mixesZero))
  have hi := ((hc.sub hv).pow 2).continuousOn.integrableOn_compact (μ := volume) hs
  have hh' := he _ hC (a (φ n))
  calc
    _ ≤ ∫ x in S, 2*((spinApprox ρ v x-v x)^2 + δ^2) := by
      apply integral_mono_of_nonneg (Eventually.of_forall fun x => sq_nonneg _)
        ((hi.add (integrable_const (δ^2))).const_mul 2)
      filter_upwards [ae_restrict_mem hs.measurableSet] with x hx
      have h1 : |u x-spinApprox ρ v x| < δ := by rw [← Real.dist_eq]; exact hn x hx
      change (v x-u x)^2 ≤ 2*((spinApprox ρ v x-v x)^2 + δ^2)
      nlinarith [sq_nonneg (v x+u x-2*spinApprox ρ v x),
        sq_lt_sq.mpr (h1.trans_le (le_abs_self δ))]
    _ < b := by
      rw [integral_const_mul,integral_add hi (integrable_const _),setIntegral_const,smul_eq_mul]
      have hi' : (∫ x in S, (spinApprox ρ v x-v x)^2) < b/4 := hh'.trans_lt hq'
      linarith [sq_nonneg δ]
end P23081
