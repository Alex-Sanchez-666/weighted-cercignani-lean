import MomentPacket
import TrialEnvelope
import TestComparison
open MeasureTheory Real Set
namespace P23081.Alignment
open P23081.V3
variable {d : ℕ} {g h f : Vel d → ℝ} {K L J R η S : ℝ} {u v : Vel d}
    {p p' : V3.Phase d} {r θ : ℝ}

/- Every log increment over a displacement of length at most one costs at
   most twice its length times K times the local radius. Subdivide the
   straight segment to remove the spurious quadratic growth in its length. -/
theorem segmentLog (hg : Packet g u K) (x y : Vel d)
    (hs : 1 + ‖x-u‖ + ‖x-y‖ ≤ S) :
    log (g x / g y) ≤ 2*K*S*‖x-y‖ := by
  have hk : 0 < K := zero_lt_one.trans_le hg.scale
  have chain (n : ℕ) : ∀ a b : Vel d, 1 + ‖a-u‖ + ‖a-b‖ ≤ S →
      ‖a-b‖ ≤ 2^n → log (g a / g b) ≤ 2*K*S*‖a-b‖ := by
    induction n with
    | zero =>
      intro a b hh hd
      rw [pow_zero] at hd
      apply (hg.shift a b ‖a-b‖ le_rfl).trans
      have h₁ : 1 + ‖a-u‖ ≤ S := by linarith [norm_nonneg (a-b)]
      have h₂ : ‖a-b‖ + ‖a-b‖^2 ≤ 2*‖a-b‖ := by nlinarith [norm_nonneg (a-b)]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left h₁ hk.le) h₂ (by positivity)
        (mul_nonneg hk.le (by linarith [norm_nonneg (a-u)]))).trans_eq (by ring)
    | succ n ih =>
      intro a b hh hd
      let m := midpoint ℝ a b
      have h₁ : ‖a-m‖ = ‖a-b‖/2 := by
        rw [← dist_eq_norm, ← dist_eq_norm a b, dist_left_midpoint, Real.norm_of_nonneg
          (by norm_num : (0:ℝ) ≤ 2)]
        ring
      have h₂ : ‖m-b‖ = ‖a-b‖/2 := by
        rw [← dist_eq_norm, ← dist_eq_norm a b, dist_midpoint_right, Real.norm_of_nonneg
          (by norm_num : (0:ℝ) ≤ 2)]
        ring
      rw [pow_succ] at hd
      have h₃ : ‖m-u‖ ≤ ‖a-m‖ + ‖a-u‖ := by
        rw [norm_sub_rev a m]
        exact norm_sub_le_norm_sub_add_norm_sub m a u
      have ha := ih a m (by linarith [norm_nonneg (a-b)]) (by linarith)
      have hb := ih m b (by linarith) (by linarith)
      rw [h₁, log_div (hg.pos a).ne' (hg.pos m).ne'] at ha
      rw [h₂, log_div (hg.pos m).ne' (hg.pos b).ne'] at hb
      rw [log_div (hg.pos a).ne' (hg.pos b).ne']
      linarith only [ha,hb]
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt ‖x-y‖ (by norm_num : (1:ℝ)<2)
  exact chain n x y hs hn.le

theorem shortLog (hg : Packet g u K) (x y : Vel d)
    (hs : 1 + ‖x-u‖ ≤ S) (hd : ‖x-y‖ ≤ 2*S) :
    log (g x / g y) ≤ 12 * K * S^2 := by
  have hk := zero_lt_one.trans_le hg.scale
  have hp : 0 < S := by linarith [norm_nonneg (x-u)]
  refine (segmentLog hg x y (show 1 + ‖x-u‖ + ‖x-y‖ ≤ 3*S by linarith)).trans ?_
  exact (mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 2*K*(3*S))).trans_eq (by ring)

theorem nearLoss (hg : Packet g u K) (hh : Packet h v L)
    (hp : ∀ x, 0 < f x) (hf : V3.Flight p p' r θ) (hx : tensor2 f f p' ≤ tensor2 f f p)
    (hr : r ≤ spread (u,v) p) :
    supporting (tensor2 f f p) (tensor2 f f p') (tensor2 g h p) (tensor2 g h p') ≤
      12*(K+L)*spread (u,v) p^2*tensor2 g h p := by
  have ht : 0 < tensor2 g h p := mul_pos (hg.pos _) (hh.pos _)
  have ht' : 0 < tensor2 g h p' := mul_pos (hg.pos _) (hh.pos _)
  have hy : 0 < tensor2 f f p' := mul_pos (hp _) (hp _)
  have hk := zero_lt_one.trans_le hg.scale
  have hl := zero_lt_one.trans_le hh.scale
  rcases le_total (tensor2 g h p) (tensor2 g h p') with hle|hle
  · exact (supporting_falling hy hx ht.le hle).trans (by positivity)
  refine (supporting_local (hy.trans_le hx) hy ht ht' hle).2.trans ?_
  rw [mul_comm (12*(K+L)*_),pair_log hg.pos hh.pos]
  apply mul_le_mul_of_nonneg_left _ ht.le
  have hz : r*θ ≤ 2*spread (u,v) p := by
    have hh' : θ ≤ 2 := by linarith [hf.ang.2,pi_le_four]
    nlinarith [hf.pos]
  have h₁ := shortLog hg _ _ (show 1 + ‖p.1-u‖ ≤ spread (u,v) p by
    simp only [spread]; linarith [norm_nonneg (p.2-v)]) (hf.left.trans hz)
  have h₂ := shortLog hh _ _ (show 1 + ‖p.2-v‖ ≤ spread (u,v) p by
    simp only [spread]; linarith [norm_nonneg (p.1-u)]) (hf.right.trans hz)
  linarith only [h₁,h₂]

/- Revision of Section 5, equation shell-cost. The displayed weight uses
   spread squared. The original release uses the coarser fourth power.
   The argument below works for the same packet hypotheses. -/
theorem momentSquare (hg : Packet g u K) (hh : Packet h v L)
    (hp : LogEnvelope f R η J) (he : 0 < η) (hu : η ≤ 2)
    (h₁ : ‖u‖ ≤ R) (h₂ : ‖v‖ ≤ R) (hw : u = v ∨ R ≤ ‖u-v‖)
    (hf : V3.Flight p p' r θ) (hx : tensor2 f f p' ≤ tensor2 f f p) :
    max (supporting (tensor2 f f p) (tensor2 f f p') (tensor2 g h p) (tensor2 g h p')) 0 ≤
      (24*(K+L)^2+260*J)*tensor2 g h p*spread (u,v) p^2*min ((r*θ)^2) (r^η) := by
  have ht : 0 < tensor2 g h p := mul_pos (hg.pos _) (hh.pos _)
  have hy : 0 < tensor2 f f p' := mul_pos (hp.pos _) (hp.pos _)
  have hj := hp.coef
  have hpow := Real.rpow_pos_of_pos hf.pos η
  have hc : 1 ≤ K+L := by linarith [hg.scale,hh.scale]
  have hr := hf.pos
  have hl := hg.local_cost hh hp.pos hf hx
  apply max_le _ (by positivity)
  rw [mul_min_of_nonneg _ _ (by positivity)]
  apply le_min
  · apply hl.trans
    have hk : 4*(K+L)^2 ≤ 24*(K+L)^2+260*J := by nlinarith
    linarith only [mul_le_mul_of_nonneg_right hk
      (show 0 ≤ tensor2 g h p * spread (u,v) p^2 * (r*θ)^2 by positivity)]
  rcases le_total r 1 with hsmall|hlarge
  · have hθ : θ ≤ 2 := by linarith [hf.ang.2,pi_le_four]
    have hp' := Real.rpow_le_rpow_of_exponent_ge hr hsmall hu
    rw [Real.rpow_two] at hp'
    have hz : (r*θ)^2 ≤ 4*r^η := by
      apply (pow_le_pow_left₀ (mul_nonneg hr.le hf.ang.1.le)
        (mul_le_mul_of_nonneg_left hθ hr.le) 2).trans
      nlinarith
    apply hl.trans
    apply le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ 4*(K+L)^2 * spread (u,v) p^2)) ht.le)
    have hk : 16*(K+L)^2 ≤ 24*(K+L)^2+260*J := by nlinarith
    linarith only [mul_le_mul_of_nonneg_right hk
      (show 0 ≤ tensor2 g h p * spread (u,v) p^2 * r^η by positivity)]
  rcases le_or_gt r (spread (u,v) p) with hnear|hfar
  · apply (nearLoss hg hh hp.pos hf hx hnear).trans
    have hk : 12*(K+L) ≤ 24*(K+L)^2+260*J := by nlinarith
    have hv := hk.trans (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hlarge he.le))
    linarith only [mul_le_mul_of_nonneg_right hv
      (show 0 ≤ tensor2 g h p * spread (u,v) p^2 by positivity)]
  have hb : R ≤ radius (u,v) := by
    rcases hw with h|h
    · have hshift := radius_shift p (u,v)
      rw [hf.rad,show radius (u,v) = 0 by simp [radius,h]] at hshift
      linarith only [hshift,hfar]
    exact h
  have hm := hp.pair_bound (u:=(u,v)) he hu hf hlarge h₁ h₂ hb
  apply (supporting_cap hy hx ht.le (mul_pos (hg.pos _) (hh.pos _)).le).trans
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm
    (by norm_num : (0:ℝ) ≤ 2)) ht.le)
  have hk : 260*J ≤ 24*(K+L)^2+260*J := le_add_of_nonneg_left (by positivity)
  linarith only [mul_le_mul_of_nonneg_right hk
    (show 0 ≤ tensor2 g h p * spread (u,v) p^2 * r^η by positivity)]

theorem coversSquared (hg : Packet g u K) (hh : Packet h v L)
    (hp : LogEnvelope f R η J) (he : 0 < η) (hu : η ≤ 2)
    (h₁ : ‖u‖ ≤ R) (h₂ : ‖v‖ ≤ R) (hw : u = v ∨ R ≤ ‖u-v‖) :
    CoversLoss f (tensor2 g h)
      (fun p => (24*(K+L)^2+260*J)*spread (u,v) p^2*tensor2 g h p) (momentCost η) := by
  intro p p' r θ hf hx
  apply (le_max_left _ _).trans
  apply (momentSquare hg hh hp he hu h₁ h₂ hw hf hx).trans
  rw [momentCost, min_comm, mul_pow]
  exact le_of_eq (by ring)

/- The actual three terms of the trial density. The two hot coefficients
   are factored out as in the expansion of X and Y in Section 4. -/
def component (g : Vel d → ℝ) (u : Vel d) (a t : ℝ)
    (h : Vel d → ℝ) (x : Vel d) : Prop :=
  (h = background g 0 a t ∧ x = 0) ∨
  (h = displaced g u ∧ x = u) ∨ (h = displaced g (-u) ∧ x = -u)

variable {ρ e U B t : ℝ} {n : ℕ} {x y : Vel d}

theorem partData (s : HotSupply g e n K U B η) (hu : ‖u‖ = R)
    (hb : Balanced d e R 0 (rare ρ η R) t)
    (hc : component g u (rare ρ η R) t h x) :
    Packet h x K ∧ ‖x‖ ≤ R ∧ (x = 0 ∨ x = u ∨ x = -u) := by
  rcases hc with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨(hb.bg_zero s).toPacket, by rw [norm_zero]; linarith [hb.shell], Or.inl rfl⟩
  · exact ⟨(s.data.displace x).toPacket, hu.le, Or.inr (Or.inl rfl)⟩
  exact ⟨(s.data.displace (-u)).toPacket, by rw [norm_neg,hu], Or.inr (Or.inr rfl)⟩

theorem apart (hu : ‖u‖ = R) (hx : x = 0 ∨ x = u ∨ x = -u)
    (hy : y = 0 ∨ y = u ∨ y = -u) : x = y ∨ R ≤ ‖x-y‖ := by
  have hd : R ≤ ‖u - -u‖ := by
    rw [sub_neg_eq_add,← two_smul ℝ u,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    linarith [norm_nonneg u]
  have he : R ≤ ‖-u-u‖ := by rw [norm_sub_rev]; exact hd
  rw [sub_neg_eq_add] at hd
  rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl <;> simp [hu,hd,he]

/- C is chosen before the shell radius, direction, the two components,
   the incident pair and the scattering angle. No packet assumption remains. -/
theorem shellCost (hd : 2 ≤ d) (hB : 0 < B) (hρ : 0 < ρ)
    (he : 0 < η) (hu : η ≤ 2) (n : ℕ) :
    ∃ (g : Vel d → ℝ) (e K U C : ℝ), HotSupply g e n K U B η ∧ 0 < C ∧
    ∀ᶠ R : ℝ in Filter.atTop,
      let a := rare ρ η R
      let t := recool d e R a
      Balanced d e R 0 a t ∧ (∃ u : Vel d, ‖u‖ = R) ∧
      ∀ u : Vel d, ‖u‖ = R →
      ∀ (g₁ g₂ : Vel d → ℝ) (x y : Vel d),
        component g u a t g₁ x → component g u a t g₂ y →
        let F := trial g u 0 a t
        ∀ {p p' : V3.Phase d} {r θ : ℝ}, V3.Flight p p' r θ →
        tensor2 F F p' ≤ tensor2 F F p →
        max (supporting (tensor2 F F p) (tensor2 F F p') (tensor2 g₁ g₂ p)
          (tensor2 g₁ g₂ p')) 0 ≤ C*tensor2 g₁ g₂ p*spread (x,y) p^2*min ((r*θ)^2) (r^η) := by
  obtain ⟨g,e,K,U,s⟩ := stretch_supply d n hB he hu
  obtain ⟨J,hJ,hlog⟩ := s.log_envelope hρ hB he
  refine ⟨g,e,K,U,24*(K+K)^2+260*J,s,by positivity,?_⟩
  have hd' : 0 < (d:ℝ) := by exact_mod_cast (by omega : 0 < d)
  filter_upwards [rare_balanced hd' hρ he s.pop.nonneg] with R hR
  refine ⟨hR,flight_center hd (zero_le_one.trans hR.shell),?_⟩
  intro u hnorm g₁ g₂ x y hx hy
  obtain ⟨hp,hx',hi⟩ := partData s hnorm hR hx
  obtain ⟨hq,hy',hj⟩ := partData s hnorm hR hy
  intro F p p' r θ hflight hle
  exact momentSquare hp hq (hlog hnorm hR) he hu hx' hy' (apart hnorm hi hj) hflight hle

#print axioms partData
#print axioms apart
#print axioms shellCost
#print axioms segmentLog
#print axioms shortLog
#print axioms nearLoss
#print axioms momentSquare
#print axioms coversSquared
end P23081.Alignment
