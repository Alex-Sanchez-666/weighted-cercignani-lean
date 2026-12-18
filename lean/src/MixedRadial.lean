import MixedCorrelation
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

lemma tracks_of_bound {g h : ℕ → ℝ}
    (he : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, |g n-h n| ≤ ε) : Tracks g h := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [he (ε/2) (by positivity)] with n hn
  rw [Real.dist_eq,sub_zero]
  exact hn.trans_lt (half_lt_self hε)

lemma Tracks.remove {u w z : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (h : Tracks (fun n => z n - c*u n) (fun n => z n - c*w n)) :
    Tracks u w := by
  have hh := (show Tendsto _ _ _ from h).const_mul (-c⁻¹)
  rw [mul_zero] at hh
  apply hh.congr'
  filter_upwards with n
  field_simp
  ring

variable {u : ℕ → Vel d → ℝ} {v : Vel d → ℝ} {M : ℝ} {x y : ℕ → Vel d}

lemma mixed_same (hu : ∀ n, SqInt (u n)) (hb : ∀ n, mass2 (u n) ≤ M)
    (hv : SqInt v) (hs : SpinClose (fun n => variation (u n) v)) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, SameCorr (variation (u n) v) ε := by
  apply hs.same (fun n => (hu n).variation hv) (M:=4*M*mass2 v) _ he
  intro n
  exact (mass2_variation (hu n) hv).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hb n) (by norm_num)) (mass2_nn v))

lemma shift_neg (hu : SqInt v) (x : Vel d) : shiftCost v (-x) = shiftCost v x := by
  simp only [shiftCost,hu.translate_diff,corr_neg]

lemma mixed_radial (hu : ∀ n, SqInt (u n)) (hb : ∀ n, mass2 (u n) ≤ M)
    (hv : SqInt v) (hc : Continuous v) (hp : 0 < mass2 v)
    (hs : SpinClose (fun n => variation (u n) v)) (hx : Tendsto x atTop (𝓝 0))
    (hy : Tendsto y atTop (𝓝 0)) (hr : ∀ n, ‖x n‖ = ‖y n‖) :
    Tracks (fun n => shiftCost (u n) (x n)) (fun n => shiftCost (u n) (y n)) := by
  have hh : Tracks (fun n => corr (variation (u n) v) (x n,-x n))
      (fun n => corr (variation (u n) v) (y n,-y n)) := by
    apply tracks_of_bound
    intro ε he
    filter_upwards [mixed_same hu hb hv hs he] with n hn using hn.radial (hr n)
  have hn := hx.neg
  have hm := hy.neg
  rw [neg_zero] at hn hm
  have h := ((mixed_corr hu hb hv hc hx hn).symm.trans hh).trans (mixed_corr hu hb hv hc hy hm)
  apply Tracks.remove (z:=fun n => 2*mass2 v*mass2 (u n)+2*pair2 v (u n)^2) hp
  apply h.congr <;> intro n <;> rw [shift_neg (hu n)] <;> ring

lemma mixed_perp (hu : ∀ n, SqInt (u n)) (hb : ∀ n, mass2 (u n) ≤ M)
    (hv : SqInt v) (hc : Continuous v) (hp : 0 < mass2 v)
    (hs : SpinClose (fun n => variation (u n) v)) (hx : Tendsto x atTop (𝓝 0))
    (hy : Tendsto y atTop (𝓝 0)) (hr : ∀ n, ⟪x n,y n⟫ = 0) :
    Tracks (fun n => shiftCost (u n) (x n+y n))
      (fun n => shiftCost (u n) (x n) + shiftCost (u n) (y n)) := by
  have hh : Tracks (fun n => corr (variation (u n) v) (x n+y n,0))
      (fun n => corr (variation (u n) v) (x n,y n)) := by
    apply tracks_of_bound
    intro ε he
    filter_upwards [mixed_same hu hb hv hs he] with n hn using hn.perp (hr n)
  have hn := hx.add hy
  rw [add_zero] at hn
  have h := ((mixed_corr hu hb hv hc hn tendsto_const_nhds).symm.trans hh).trans
    (mixed_corr hu hb hv hc hx hy)
  apply Tracks.remove (z:=fun n => 2*mass2 v*mass2 (u n)+2*pair2 v (u n)^2)
    (by positivity : 0 < mass2 v / 2)
  have hz (n) : shiftCost (u n) 0 = 0 := by
    rw [shiftCost,(hu n).translate_diff,corr_zero]; ring
  simpa only [hz,add_zero] using h

end P23081.V3

