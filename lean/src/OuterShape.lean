import InverseAngular
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

def outerShape (F L : ℝ → ℝ) :=
  ∀ᶠ s : ℝ in atTop, 1 ≤ L s ∧ (∀ θ ∈ front, F (s*θ) ≤ 3*L s) ∧
    ∀ θ : ℝ, (1/√s) ≤ θ → L s ≤ F (s*θ)

lemma sqrt_zone {s θ : ℝ} (hs : 0 < s) (ht : (1/√s) ≤ θ) : s ≤ (s*θ)^2 := by
  have hp : 0 < √s := by positivity
  have hi : √s ≤ s*θ := by
    have hm := (div_le_iff₀ hp).mp ht
    have hb := mul_le_mul_of_nonneg_right hm hp.le
    rwa [one_mul,mul_assoc,← sq,Real.sq_sqrt hs.le,mul_comm θ] at hb
  exact (Real.sq_sqrt hs.le).symm.le.trans (pow_le_pow_left₀ hp.le hi 2)

lemma count_outer : outerShape countKick (fun _ => 1) := by
  filter_upwards [eventually_ge_atTop (1:ℝ)] with s hs
  refine ⟨le_rfl,fun x _ => (min_le_left _ _).trans (by norm_num),?_⟩
  intro θ ht
  exact le_min le_rfl (hs.trans (sqrt_zone (zero_lt_one.trans_le hs) ht))

lemma log_outer : outerShape logKick log := by
  filter_upwards [eventually_ge_atTop (1+(π/2)^2),
    tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ))] with s hs hl
  have h : 1 ≤ s := by linarith [sq_nonneg (π/2)]
  have hp := zero_lt_one.trans_le h
  refine ⟨hl,?_,?_⟩
  · intro θ hθ
    have hi := pow_le_pow_left₀ hθ.1.le hθ.2 2
    have he : 1+(s*θ)^2 ≤ s^3 := by
      rw [mul_pow]
      linarith [mul_le_mul_of_nonneg_left hi (sq_nonneg s),
        mul_le_mul_of_nonneg_left hs (sq_nonneg s),one_le_pow₀ h (n:=2)]
    apply (Real.log_le_log (by positivity) he).trans
    rw [Real.log_pow]; norm_num
  intro θ ht
  apply Real.log_le_log hp
  exact (sqrt_zone hp ht).trans (le_add_of_nonneg_left zero_le_one)

lemma split_scale {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1) :
    ∀ᶠ s : ℝ in atTop, 1 ≤ s ∧ 1 ≤ log s ∧ 1/s ≤ u ∧ 1/√s ≤ u ∧
      log s / 4 ≤ log u - log (1/√s) ∧ log u - log (1/s) ≤ log s := by
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop ((1/u)^2),
    eventually_ge_atTop (1/u),tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ)),
    tendsto_log_atTop.eventually (eventually_ge_atTop (-4*log u))] with s hs hs' hv h₁ h₂
  have hp := zero_lt_one.trans_le hs
  have hh : 1/u ≤ √s := (Real.le_sqrt (by positivity) hp.le).mpr hs'
  refine ⟨hs,h₁,?_,?_,?_,?_⟩
  · rw [div_le_iff₀ hp]; linarith [(div_le_iff₀ hu).mp hv]
  · rw [div_le_iff₀ (by positivity)]; linarith [(div_le_iff₀ hu).mp hh]
  · rw [one_div,Real.log_inv,Real.log_sqrt hp.le]; linarith
  rw [one_div,Real.log_inv]; linarith [Real.log_nonpos hu.le hu']

end P23081.V3

