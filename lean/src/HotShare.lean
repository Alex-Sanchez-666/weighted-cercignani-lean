import ColdParameters
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

def hotShare (d : ℕ) (e t τ R : ℝ) :=
  spareHeat d e t τ / (2 * (R^2 + (e - d/t^2)))

variable {e t τ R c S H₀ : ℝ}

lemma share_vanish (d : ℕ) (e t τ : ℝ) :
    Tendsto (hotShare d e t τ) atTop (𝓝 0) := by
  have hu : Tendsto (fun R : ℝ => 2*(R^2 + (e-d/t^2))) atTop atTop := by
    apply tendsto_atTop_mono' _ _ (tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop)
    filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (2*(d/t^2-e))] with R hr hs
    dsimp; nlinarith
  exact (tendsto_const_nhds (x:=spareHeat d e t τ)).div_atTop hu

lemma share_balance (h : 0 < spareHeat d e t τ)
    (hh : |e - d/t^2| < R^2) :
    let a := hotShare d e t τ R
    0 < a ∧ spareHeat d e t τ / 4 ≤ R^2 * a ∧
      (1-portion τ a)*(d/t^2) + heat e R τ a = d := by
  have hj := abs_lt.mp hh
  have hd : 0 < 2 * (R^2 + (e - d/t^2)) := by linarith
  let a := hotShare d e t τ R
  have ha : 0 < a := div_pos h hd
  have hm : a * (2*(R^2 + (e - d/t^2))) = spareHeat d e t τ := div_mul_cancel₀ _ hd.ne'
  refine ⟨ha,?_,?_⟩
  · change spareHeat d e t τ / 4 ≤ R^2 * a
    linarith [mul_le_mul_of_nonneg_left hj.2.le ha.le]
  change (1-portion τ a)*(d/t^2) + heat e R τ a = d
  unfold heat portion
  unfold spareHeat coldGap at hm
  linarith only [hm]

lemma share_pow (h : 0 < spareHeat d e t τ) :
    ∀ᶠ R : ℝ in atTop, R^2 * hotShare d e t τ R ≤ spareHeat d e t τ := by
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (2*(d/t^2-e))] with R hr hs
  have ht : R^2 ≤ 2 * (R^2 + (e - d/t^2)) := by nlinarith
  have hd : 0 < 2 * (R^2 + (e - d/t^2)) := by nlinarith
  rw [hotShare,← mul_div_assoc,div_le_iff₀ hd,mul_comm (R^2)]
  exact mul_le_mul_of_nonneg_left ht h.le

end P23081.V3

