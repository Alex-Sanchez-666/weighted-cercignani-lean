import LocalWeight
open MeasureTheory Real Set Filter
namespace P23081
variable {g : R3 → ℝ} {x y : R3}
open scoped Classical NNReal ContDiff
variable {K : Kernel} {k R H D ν r t : ℝ} {w : ℝ → ℝ}

open Metric

theorem WindowFamily.estimate (h : WindowFamily K k) : TailEstimate K k := by
  obtain ⟨H,hH,hs⟩ := partnerSmall k
  obtain ⟨R,D,w,hw⟩ := h H hH
  obtain ⟨C,hC,hc⟩ := localWeight k (R+1)
  let P := (4:ℝ)^|k|
  let m := ∫ y, partnerDensity k y
  have hp : 0 < P := by unfold P; positivity
  have hm : 0 ≤ m := integral_nonneg fun y => (partnerDensityPos k y).le
  have hd := hw.cost
  have hu := unitFractionPos
  let B := 16*P*D + (4*P*m+unitFraction)*C
  have hb : 0 < B := by unfold B; positivity
  refine ⟨closedBall 0 (R+1),isCompact_closedBall _ _,B/(unitFraction/2),by positivity,?_⟩
  intro g hg ht a
  obtain ⟨L,hl⟩ := ContDiff.lipschitzWith_of_hasCompactSupport ht hg (by simp)
  let f := g-mode a
  let J := ∫ x in closedBall (0:R3) (R+1), (g x-mode a x)^2
  have hi : Integrable (fun x => velocityDensity k x * f x^2) :=
    residualInt hg.continuous ht k a
  have h0 : 0 ≤ energy k f := integral_nonneg fun x =>
    mul_nonneg (velocityDensityPos k x).le (sq_nonneg _)
  have hj : 0 ≤ J := integral_nonneg fun _ => sq_nonneg _
  have hq := formNonneg K g
  have hf : Continuous f := hg.continuous.sub (modeCont a)
  have he : localEnergy k f (closedBall 0 (R+1)) ≤ C*J := hc f hf
  obtain ⟨h1,h2⟩ := localSplit hw.radius hi
  have h3 := hw.transfer hl a hi
  have hi' : localEnergy k f (outerSpeed (R+1))*unitFraction ≤
      P * (4*(D*(4*quadraticForm K g) + localEnergy k f unitSpeed*m +
        2*(energy k f * ∫ y in outerSpeed (H-1), partnerDensity k y))) := h3
  change P*8*(∫ y in outerSpeed (H-1), partnerDensity k y) ≤ unitFraction/2 at hs
  change energy k f ≤ B/(unitFraction/2)*(quadraticForm K g + J)
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  have h4 : energy k f * (unitFraction/2) ≤ 16*P*D*quadraticForm K g +
      (4*P*m+unitFraction)*C*J := by
    linarith only [hi',mul_le_mul_of_nonneg_right hs h0,
      mul_le_mul_of_nonneg_right (h1.trans he) (by positivity : 0 ≤ 4*P*m),
      mul_le_mul_of_nonneg_right (h2.trans (add_le_add le_rfl he)) hu.le]
  unfold B
  linarith only [h4,show 0 ≤ 16*P*D*J by positivity,
    show 0 ≤ (4*P*m+unitFraction)*C*quadraticForm K g by positivity]
end P23081
