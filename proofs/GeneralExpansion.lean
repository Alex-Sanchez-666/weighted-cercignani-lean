import Curvature
import Cubic
open MeasureTheory Real Filter Set Topology
open scoped NNReal ContDiff
namespace P23081
noncomputable def perturb (h : R3 → ℝ) (e : ℝ) (x : R3) := 1+e*h x

theorem perturbClass {m L : ℝ} (hm : 0 < m) (hm' : m < 1) (hl : 1 < L)
    {h : R3 → ℝ} (hs : ContDiff ℝ ∞ h) (hc : HasCompactSupport h) :
    ∀ᶠ e in 𝓝 (0:ℝ), RatioClass m L (perturb h e) := by
  obtain ⟨H,hH⟩ := hc.exists_bound_of_continuous hs.continuous
  have ht : Tendsto (fun e : ℝ => |e| * H) (𝓝 0) (𝓝 0) := by
    simpa using (continuousAt_id (x := (0:ℝ))).abs.tendsto.mul_const H
  filter_upwards [ht.eventually (gt_mem_nhds (show 0 < min (1-m) (L-1) from
    lt_min (by linarith) (by linarith)))] with e he
  refine ⟨hm,hm',hl,?_,contDiff_const.add (contDiff_const.mul hs),?_⟩
  · intro x
    have hb : |e*h x| < min (1-m) (L-1) := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left (by simpa using hH x) (abs_nonneg _)).trans_lt he
    unfold perturb
    constructor <;> linarith [(abs_lt.mp (lt_min_iff.mp hb).1).1,(abs_lt.mp (lt_min_iff.mp hb).2).2]
  · apply HasCompactSupport.intro hc
    intro x hx
    have hz : h x = 0 := not_ne_iff.mp (fun hn => hx (subset_tsupport _ hn))
    simp [perturb,hz]

theorem cubicIntegral (K : Kernel) {h : R3 → ℝ} {B : ℝ≥0} (hb : LipschitzWith B h)
    {H e : ℝ} (hh : ∀ x, |h x| ≤ H) (he : |e| * H ≤ 1/2) :
    |D K (fun x => M x * perturb h e x) - e^2*quadraticForm K h| ≤
      20*|e|^3*H*(B:ℝ)^2*(∫ z, ‖jump z‖^2 ∂collisionMeasure K) := by
  let f := integrand (perturb h e)
  let q := fun z => e^2*(inc h z^2/4)
  let C := 20*|e|^3*H*(B:ℝ)^2
  have hq : Integrable q (collisionMeasure K) := (formInt K hb).const_mul _
  have hm : Measurable f := by
    have ht := hb.continuous.measurable
    have hj := jump_meas
    unfold f integrand perturb diss
    fun_prop
  have hI : Integrable (fun z => ‖jump z‖^2) (collisionMeasure K) := (boltzmann K).finite
  have hc := hI.const_mul C
  have hp (z : Phase) : |f z-q z| ≤ C * ‖jump z‖^2 := by
    have h₁ := hb.dist_le_mul (z.1.1 + jump z) z.1.1
    have h₂ := hb.dist_le_mul (z.1.2 - jump z) z.1.2
    simp only [Real.norm_eq_abs,dist_eq_norm,add_sub_cancel_left,sub_right_comm,sub_self,zero_sub,norm_neg] at h₁ h₂
    let R := 2*(B:ℝ)*‖jump z‖
    have hr : R/2 = (B:ℝ)*‖jump z‖ := by unfold R; ring
    have hu := cubicPoint (hh z.1.1) (hh z.1.2) (hh (z.1.1+jump z)) (hh (z.1.2-jump z))
      he (R := R) (h₁.trans_eq hr.symm) (h₂.trans_eq hr.symm)
    exact hu.trans (le_of_eq (by unfold C R; ring))
  have hi : Integrable (fun z => f z-q z) (collisionMeasure K) :=
    hc.mono' (hm.aestronglyMeasurable.sub hq.aestronglyMeasurable)
      (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hp z)
  have hf : Integrable f (collisionMeasure K) := by
    change Integrable (f-q) _ at hi
    simpa only [sub_add_cancel] using hi.add hq
  have hu := abs_integral_le_integral_abs.trans (integral_mono hi.abs hc (fun z => hp z))
  rw [integral_sub hf hq,integral_const_mul,integral_const_mul] at hu
  rw [dissipation]
  exact hu

theorem generalExpansion (K : Kernel) {h : R3 → ℝ} (hs : ContDiff ℝ ∞ h) (hc : HasCompactSupport h) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ e in 𝓝 (0:ℝ),
      |D K (fun x => M x * perturb h e x) - e^2*quadraticForm K h| ≤ C * |e|^3 := by
  obtain ⟨B,hb⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hs (by simp)
  obtain ⟨H,hh⟩ := hc.exists_bound_of_continuous hs.continuous
  simp only [Real.norm_eq_abs] at hh
  have hH := (abs_nonneg _).trans (hh 0)
  have hi : 0 ≤ ∫ z, ‖jump z‖^2 ∂collisionMeasure K := integral_nonneg (fun _ => sq_nonneg _)
  refine ⟨20*H*(B:ℝ)^2*(∫ z, ‖jump z‖^2 ∂collisionMeasure K),by positivity,?_⟩
  have ht : Tendsto (fun e : ℝ => |e| * H) (𝓝 0) (𝓝 0) := by
    simpa using (continuousAt_id (x := (0:ℝ))).abs.tendsto.mul_const H
  filter_upwards [ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))] with e he
  exact (cubicIntegral K hb hh (le_of_lt he)).trans (le_of_eq (by ring))
end P23081
