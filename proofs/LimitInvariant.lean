import MeanJump
open MeasureTheory Real Set Filter
namespace P23081
variable {g : R3 → ℝ} {x y : R3}

open Topology Metric
open scoped NNReal
variable {K : Kernel} {f : ℕ → R3 → ℝ} {a : ℕ → Coeff} {u : R3 → ℝ}

theorem jumpLimitZero (hk : CutoffRegime K ∨ ∃ ν, GrazingRegime K ν)
    (hl : ∀ n, ∃ C : ℝ≥0, LipschitzWith C (f n))
    (hq : Tendsto (fun n => quadraticForm K (f n)) atTop (𝓝 0))
    (hu : Continuous u) (hm : ∀ S, IsCompact S → MeanLimit S (fun n => f n-mode (a n)) u)
    (L : R3 ≃ₗᵢ[ℝ] R3) (p : SpinDomain) (hp : p.1 ≠ p.2) : fixedJump L u p = 0 := by
  have ho : IsOpen {z : SpinDomain | z.1 ≠ z.2} := isOpen_ne_fun continuous_fst continuous_snd
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hp)
  have ht := isCompact_closedBall p r
  obtain ⟨B,hB,h⟩ := fixedLocalReal hk ht (fun _ hz => hs hz)
  have hf (n : ℕ) : Continuous (f n - mode (a n)) :=
    (hl n).choose_spec.continuous.sub (modeCont _)
  have hh : MeanLimit (closedBall p r) (fun n => fixedJump L (f n-mode (a n))) (fun _ => 0) := by
    have he := hq.const_mul B
    rw [mul_zero] at he
    unfold MeanLimit
    simp only [sub_zero]
    exact squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _)
      (fun n => h L _ (hl n).choose_spec (a n)) he
  exact (meanJump hf hu hm L ht).unique hh ht (fun n => fixedContinuous (hf n) L)
    (fixedContinuous hu L) continuous_const isOpen_ball ball_subset_closedBall (mem_ball_self hr)

theorem allJumpsInvariant (hh : ∀ L : R3 ≃ₗᵢ[ℝ] R3, ∀ p : SpinDomain, p.1 ≠ p.2 →
    fixedJump L u p = 0) : PairInvariant u := by
  intro c x y hxy
  by_cases hx : x = 0
  · have hy := norm_eq_zero.mp (hxy.symm.trans (by simp [hx]))
    rw [hx,hy]
  let L := reflectIso (x-y)
  have hL : L x = y := refl_send _ _ (by rw [hxy])
  have he := hh L (c+x,c-x) (by
    change c+x ≠ c-x
    intro he
    apply hx
    have ht : (2:ℝ) • x = 0 := by
      rw [show (2:ℝ) • x = (c+x)-(c-x) by module,he,sub_self]
    exact (smul_eq_zero.mp ht).resolve_left (by norm_num))
  simp only [fixedJump,afterPlus,afterMinus,show c+x-(c-x) = (2:ℝ) • x by module,map_smul,hL] at he
  rw [show (1/2:ℝ) • (c+x+(c-x)+(2:ℝ) • y) = c+y by module,
      show (1/2:ℝ) • (c+x+(c-x)-(2:ℝ) • y) = c-y by module] at he
  linarith
end P23081
