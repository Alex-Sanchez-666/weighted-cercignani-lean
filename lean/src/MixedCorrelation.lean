import MixedSlide
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {U : ℕ → Vel d → ℝ} {u v : Vel d → ℝ} {M : ℝ} {x y : ℕ → Vel d}

lemma corr_variation (hu : SqInt u) (hv : SqInt v) (x y : Vel d) :
    corr (variation u v) (x,y) = corr v y * corr u x + corr v x * corr u y +
      pair2 (slide x u) v * pair2 (slide y v) u +
      pair2 (slide y u) v * pair2 (slide x v) u := by
  have h := hu.tensor hv
  have k := hv.tensor hu
  have ha (F : Phase d → ℝ) (hf : SqInt F) :
      pair2 F (variation u v) = pair2 F (tensor2 u v) + pair2 F (tensor2 v u) := by
    rw [pair2_comm,variation,pair2_add h k hf,pair2_comm _ F,pair2_comm _ F]
  rw [corr,show slide (x,y) (variation u v) = slide (x,y) (tensor2 u v) + slide (x,y) (tensor2 v u)
    from rfl,pair2_add (h.slide _) (k.slide _) (hu.variation hv),ha _ (h.slide _),
    ha _ (k.slide _)]
  simp only [slide_tensor,pair2_tensor,corr]
  ring

def shiftCost (u : Vel d → ℝ) (x : Vel d) := mass2 (slide x u-u)

lemma mixed_corr (hu : ∀ n, SqInt (U n)) (hb : ∀ n, mass2 (U n) ≤ M)
    (hv : SqInt v) (hc : Continuous v) (hx : Tendsto x atTop (𝓝 0)) (hy : Tendsto y atTop (𝓝 0)) :
    Tracks (fun n => corr (variation (U n) v) (x n,y n))
      (fun n => 2*mass2 v*mass2 (U n)+2*pair2 v (U n)^2 -
        (mass2 v/2)*(shiftCost (U n) (x n)+shiftCost (U n) (y n))) := by
  have hh (x y : ℕ → Vel d) (ht : Tendsto y atTop (𝓝 0)) :=
    (tracks_fixed hv hc ht).mul (Tracks.refl (fun n => corr (U n) (x n)))
      (fun n => ((hu n).corr_bound _).trans (hb n))
      (fun _ => (abs_of_nonneg (mass2_nn v)).le)
  refine ((((hh x y hy).add (hh y x hx)).add (tracks_cross hu hb hv hc hx hy)).add
    (tracks_cross hu hb hv hc hy hx)).congr (fun n => (corr_variation (hu n) hv _ _).symm) ?_
  intro n
  simp only [shiftCost,(hu n).translate_diff]
  ring

end P23081.V3

