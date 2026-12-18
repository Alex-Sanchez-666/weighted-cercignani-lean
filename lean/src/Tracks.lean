import ZeroDissipation
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

def Tracks (u v : ℕ → ℝ) := Tendsto (fun n => u n - v n) atTop (𝓝 0)

variable {u v w z : ℕ → ℝ}

lemma Tracks.refl (u : ℕ → ℝ) : Tracks u u := by
  simp [Tracks]

lemma Tracks.symm (h : Tracks u v) : Tracks v u := by
  simpa only [neg_sub,neg_zero] using (show Tendsto _ _ _ from h).neg

lemma Tracks.trans (h : Tracks u v) (k : Tracks v w) : Tracks u w := by
  simpa only [sub_add_sub_cancel,add_zero] using (show Tendsto _ _ _ from h).add k

lemma Tracks.add (h : Tracks u v) (k : Tracks w z) :
    Tracks (fun n => u n + w n) (fun n => v n + z n) := by
  simpa only [sub_add_sub_comm,add_zero] using (show Tendsto _ _ _ from h).add k

lemma Tracks.congr (h : Tracks u v) (hx : ∀ n, u n = w n) (hy : ∀ n, v n = z n) : Tracks w z := by
  rwa [← funext hx,← funext hy]

lemma Tracks.scale (h : Tracks u v) (c : ℝ) :
    Tracks (fun n => c * u n) (fun n => c*v n) := by
  simpa only [mul_sub,mul_zero] using (show Tendsto _ _ _ from h).const_mul c

lemma Tracks.mul {M N : ℝ} (h : Tracks u v) (k : Tracks w z)
    (hb : ∀ n, |w n| ≤ M) (hc : ∀ n, |v n| ≤ N) :
    Tracks (fun n => u n * w n) (fun n => v n * z n) := by
  have hh := (show Tendsto _ _ _ from h).zero_mul_isBoundedUnder_le (g:=w)
    ⟨M,eventually_map.mpr (Eventually.of_forall fun n => by simpa only [comp_apply,Real.norm_eq_abs] using hb n)⟩
  have hk := (show Tendsto _ _ _ from k).zero_mul_isBoundedUnder_le (g:=v)
    ⟨N,eventually_map.mpr (Eventually.of_forall fun n => by simpa only [comp_apply,Real.norm_eq_abs] using hc n)⟩
  have ht := hh.add hk
  rw [add_zero] at ht
  apply ht.congr'
  filter_upwards with n
  ring

end P23081.V3

