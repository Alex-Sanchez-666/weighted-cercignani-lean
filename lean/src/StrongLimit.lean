import RotationBridge
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

section
variable {E : Type*} [MeasureSpace E] {u v : ℕ → E → ℝ} {x y : E → ℝ}

lemma Strong2.subseq (h : Strong2 u x) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    Strong2 (u ∘ φ) x := h.comp hφ.tendsto_atTop

lemma Strong2.to_vec (h : Strong2 u x) (hu : ∀ n, SqInt (u n)) (hx : SqInt x) :
    Tendsto (fun n => (hu n).vec) atTop (𝓝 hx.vec) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have hh := (show Tendsto _ _ _ from h).sqrt
  simpa only [← fun n => (hu n).dist_sq hx,sqrt_sq dist_nonneg,Real.sqrt_zero] using hh

theorem Strong2.mass (h : Strong2 u x) (hu : ∀ n, SqInt (u n)) (hx : SqInt x) :
    Tendsto (fun n => mass2 (u n)) atTop (𝓝 (mass2 x)) := by
  simpa only [fun n => (hu n).norm_sq,hx.norm_sq] using (h.to_vec hu hx).norm.pow 2

theorem Strong2.cost (h : Strong2 u x) (hu : ∀ n, SqInt (u n)) (hx : SqInt x) :
    Tendsto (fun n => sqCost (u n-x)) atTop (𝓝 0) := by
  have he := (ENNReal.continuous_ofReal.tendsto 0).comp h
  simpa only [comp_def,ENNReal.ofReal_zero,fun n => ((hu n).sub hx).cost] using he

theorem Strong2.add (h : Strong2 u x) (k : Strong2 v y)
    (hu : ∀ n, SqInt (u n)) (hv : ∀ n, SqInt (v n)) (hx : SqInt x) (hy : SqInt y) :
    Strong2 (fun n => u n + v n) (x+y) := by
  have ht := (h.to_vec hu hx).add (k.to_vec hv hy)
  have hp := (tendsto_iff_dist_tendsto_zero.mp ht).pow 2
  unfold Strong2
  simp_rw [← fun n => ((hu n).add (hv n)).dist_sq (hx.add hy)]
  rw [zero_pow (by decide : 2 ≠ 0)] at hp
  exact hp

theorem SqInt.eq_ae (hu : SqInt x) (hv : SqInt y) (he : mass2 (x-y) = 0) :
    x =ᵐ[volume] y := by
  have h := (integral_eq_zero_iff_of_nonneg (fun z => sq_nonneg ((x-y) z)) (hu.sub hv).int).mp he
  filter_upwards [h] with z hz
  simpa [sub_eq_zero] using hz

end

theorem Strong2.tensor {u v : ℕ → Vel d → ℝ} {x y : Vel d → ℝ} (h : Strong2 u x)
    (k : Strong2 v y) (hu : ∀ n, SqInt (u n)) (hv : ∀ n, SqInt (v n)) (hx : SqInt x) (hy : SqInt y) :
    Strong2 (fun n => tensor2 (u n) (v n)) (tensor2 x y) := by
  have ht := ((show Tendsto _ _ _ from h).mul (k.mass hv hy)).add
    (tendsto_const_nhds (x:=mass2 x) |>.mul k)
  have hl := ht.const_mul 2
  rw [zero_mul,mul_zero,add_zero,mul_zero] at hl
  refine squeeze_zero (fun _ => mass2_nn _) (fun n => ?_) hl
  have hsub : tensor2 (u n) (v n) - tensor2 x y =
      tensor2 (u n-x) (v n) + tensor2 x (v n-y) := by ext; simp [tensor2]; ring
  rw [hsub]
  apply (mass2_add_le (((hu n).sub hx).tensor (hv n)) (hx.tensor ((hv n).sub hy))).trans
  simp only [mass2_tensor,le_refl]

end P23081.V3

