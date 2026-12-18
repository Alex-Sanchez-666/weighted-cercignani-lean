import GeneralExpansion
open MeasureTheory Real Set Filter Topology
open scoped ContDiff
namespace P23081

theorem perturbEnergy {m L : ℝ} {h : R3 → ℝ} (hs : Continuous h) (hc : HasCompactSupport h)
    {e : ℝ} (hp : RatioClass m L (perturb h e)) (q : ℝ) :
    e^2*energy q h ≤ 2*L*E q (perturb h e) ∧ 2*m*E q (perturb h e) ≤ e^2*energy q h := by
  let p := perturb h e
  have hi : Integrable (fun x => M x * speed x^q * Phi (p x)) := by
    apply Continuous.integrable_of_hasCompactSupport
    · have hw : Continuous (fun x => speed x ^ q) :=
        (show Continuous speed by unfold speed; fun_prop).rpow_const (fun x => Or.inl (speed_pos x).ne')
      have ht : Continuous p := hp.smooth.continuous
      have hl := ht.log (fun x => (hp.lower.trans_le (hp.bounds x).1).ne')
      exact ((show Continuous M by unfold M gaussian; fun_prop).mul hw).mul
        (((ht.mul hl).sub ht).add continuous_const)
    apply HasCompactSupport.intro hc
    intro x hx
    have hz : h x = 0 := not_ne_iff.mp (fun hn => hx (subset_tsupport _ hn))
    simp [p,perturb,hz,Phi]
  have ht (x : R3) := phiSharp hp.lower hp.low.le hp.high.le (hp.bounds x)
  have he (x : R3) : (p x-1)^2 = e^2*h x^2 := by simp [p,perturb,mul_pow]
  have hj := energyIntCompact hs hc q
  unfold energy E
  rw [← integral_const_mul,← integral_const_mul,← integral_const_mul]
  constructor
  · apply integral_mono (hj.const_mul _) (hi.const_mul _)
    intro x
    have hu := (ht x).2
    change (p x-1)^2 ≤ 2*L*Phi (p x) at hu
    rw [he] at hu
    linarith [mul_le_mul_of_nonneg_left hu (mul_pos (Mpos x) (rpow_pos_of_pos (speed_pos x) q)).le]
  · apply integral_mono (hi.const_mul _) (hj.const_mul _)
    intro x
    have hu := (ht x).1
    change 2*m*Phi (p x) ≤ (p x-1)^2 at hu
    rw [he] at hu
    linarith [mul_le_mul_of_nonneg_left hu (mul_pos (Mpos x) (rpow_pos_of_pos (speed_pos x) q)).le]

theorem necessaryAlong {K : Kernel} {q c : ℝ} (hc : 0 < c) {h : R3 → ℝ}
    (hs : ContDiff ℝ ∞ h) (ht : HasCompactSupport h)
    (hineq : ∀ᶠ e in 𝓝[>] (0:ℝ), c*E q (perturb h e) ≤ D K (fun x => M x*perturb h e x)) :
    c/2 * energy q h ≤ quadraticForm K h := by
  obtain ⟨C,_,hC⟩ := generalExpansion K hs ht
  have hu (L : ℝ) (hl : 1 < L) : c*energy q h ≤ 2*L*quadraticForm K h := by
    have hp := perturbClass (by norm_num : (0:ℝ) < 1/2) (by norm_num) hl hs ht
    have hh : ∀ᶠ e in 𝓝[>] (0:ℝ), c*energy q h ≤ 2*L*(quadraticForm K h + C*e) := by
      filter_upwards [self_mem_nhdsWithin,hineq,hC.filter_mono nhdsWithin_le_nhds,
        hp.filter_mono nhdsWithin_le_nhds] with e he hd ha hb
      have he' : 0 < e := he
      rw [abs_of_pos he'] at ha
      have hi := (perturbEnergy hs.continuous ht hb q).1
      have hL : 0 ≤ 2*L := by linarith
      apply le_of_mul_le_mul_left _ (sq_pos_of_pos he')
      linarith [mul_le_mul_of_nonneg_left hi hc.le,mul_le_mul_of_nonneg_left hd hL,
        mul_le_mul_of_nonneg_left (abs_le.mp ha).2 hL]
    have hlim : Tendsto (fun e : ℝ => 2*L*(quadraticForm K h+C*e)) (𝓝[>] 0)
        (𝓝 (2*L*quadraticForm K h)) := by
      have hcont : Continuous (fun e : ℝ => 2*L*(quadraticForm K h+C*e)) := by fun_prop
      simpa using (hcont.continuousWithinAt (s := Ioi (0:ℝ)) (x := 0)).tendsto
    exact ge_of_tendsto hlim hh
  have hlim : Tendsto (fun L : ℝ => 2*L*quadraticForm K h) (𝓝[>] 1)
      (𝓝 (2*1*quadraticForm K h)) := by
    apply Continuous.continuousWithinAt (by fun_prop)
  have hfinal : c*energy q h ≤ 2*1*quadraticForm K h := ge_of_tendsto hlim (by
    filter_upwards [self_mem_nhdsWithin] with L hL using hu L hL)
  linarith

def Matches (A : Set (R3 → ℝ)) (p : R3 → ℝ) :=
  ∀ a ∈ A, (∫ x, M x*(p x-1)*a x) = 0

def Homogeneous (A : Set (R3 → ℝ)) (h : R3 → ℝ) :=
  ∀ a ∈ A, (∫ x, M x*h x*a x) = 0

def Controls (K : Kernel) (m L q : ℝ) (A : Set (R3 → ℝ)) :=
  ∃ c : ℝ, 0 < c ∧ ∀ p, RatioClass m L p → Physical p → Matches A p →
    c*E q p ≤ D K (fun x => M x*p x)

theorem scaledMoment (h a : R3 → ℝ) (e : ℝ) :
    (∫ x, M x*(perturb h e x-1)*a x) = e*(∫ x, M x*h x*a x) := by
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  unfold perturb
  ring

theorem necessary {K : Kernel} {q m L : ℝ} {A : Set (R3 → ℝ)}
    (hm : 0 < m) (hm' : m < 1) (hl : 1 < L)
    (hctrl : Controls K m L q A) :
    ∃ c : ℝ, 0 < c ∧ ∀ h, ContDiff ℝ ∞ h → HasCompactSupport h →
      Homogeneous (Set.range mode) h → Homogeneous A h →
      c/2*energy q h ≤ quadraticForm K h := by
  obtain ⟨c,hc,hbound⟩ := hctrl
  refine ⟨c,hc,?_⟩
  intro h hs ht hphys hA
  apply necessaryAlong hc hs ht
  filter_upwards [(perturbClass hm hm' hl hs ht).filter_mono nhdsWithin_le_nhds] with e he
  apply hbound _ he
  · intro a
    rw [scaledMoment,hphys (mode a) ⟨a,rfl⟩,mul_zero]
  · intro a ha
    rw [scaledMoment,hA a ha,mul_zero]
end P23081
