import SurfaceBand
open MeasureTheory Real Set Filter
open scoped Classical
namespace P23081
variable {s : ℕ} {d t M : ℝ} {p q : TreeField}
variable {x : GasTuple s} {Y : ℝ → GasTuple s} {L : Set (GasTuple s)} {i : Fin s} {w : R3}
variable {h : R3 → ℝ} {T e A B : ℝ} {f : GasField}

variable {v n : R3} {r : ℝ}
variable {ρ η : ℝ} {j : Fin s}
open Metric

theorem planeAxis (q n : R3) :
    ∃ e : R3, ‖e‖ = 1 ∧ inner ℝ q e = 0 ∧ inner ℝ n e = 0 := by
  let L := ((innerₗ R3) q).prod ((innerₗ R3) n)
  have hh : ¬ Function.Injective L := by
    intro h
    have h₁ := LinearMap.finrank_le_finrank_of_injective h
    rw [Module.finrank_prod,finrank_euclideanSpace_fin,Module.finrank_self] at h₁
    norm_num at h₁
  unfold Function.Injective at hh
  push_neg at hh
  obtain ⟨a,b,he,hne⟩ := hh
  have hz : L (a-b) = 0 := by rw [map_sub,he,sub_self]
  have hq : inner ℝ q (a-b) = 0 := congrArg Prod.fst hz
  have hn : inner ℝ n (a-b) = 0 := congrArg Prod.snd hz
  refine ⟨‖a-b‖⁻¹ • (a-b),?_,?_,?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),inv_mul_cancel₀
      (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne))]
  · rw [real_inner_smul_right,hq,mul_zero]
  rw [real_inner_smul_right,hn,mul_zero]

theorem lineProjection {q u e : R3} (he : ‖e‖ = 1) (hq : inner ℝ q e = 0)
    (hu : ¬ OffLine η q u) : |inner ℝ u e| < η := by
  unfold OffLine at hu
  push_neg at hu
  obtain ⟨a,ha⟩ := hu
  have hh := abs_real_inner_le_norm (u-a • q) e
  rw [inner_sub_left,real_inner_smul_left,hq,mul_zero,sub_zero,he,mul_one] at hh
  exact hh.trans_lt ha

theorem offLineClosed {α : Type*} [TopologicalSpace α] {q u : α → R3}
    (hq : Continuous q) (hu : Continuous u) (η : ℝ) :
    IsClosed {a | OffLine η (q a) (u a)} := by
  simp only [OffLine,setOf_forall]
  exact isClosed_iInter fun r => isClosed_le continuous_const (hu.sub (hq.const_smul r)).norm

theorem addedProjection {q z e : R3} (he : ‖e‖ = 1) (hq : inner ℝ q e = 0)
    (hn : inner ℝ n e = 0)
    (h : ¬ OffLine η (q-d • n) (w+backwardKick v w n-z)) :
    w ∈ narrowBand e (inner ℝ z e) η := by
  have hu := lineProjection he (show inner ℝ (q-d • n) e = 0 by
    rw [inner_sub_left,real_inner_smul_left,hn,hq]; ring) h
  have hk : inner ℝ (backwardKick v w n) e = 0 := by
    unfold backwardKick kick
    split <;> simp [real_inner_smul_left,hn]
  rw [inner_sub_left,inner_add_left,hk,add_zero] at hu
  exact hu.le

theorem recoilProjection {q z e : R3} (he : ‖e‖ = 1) (hq : inner ℝ q e = 0)
    (hρ : 0 < ρ) (hn : ρ ≤ |inner ℝ n e|) (hg : 0 < inner ℝ (v-w) n)
    (h : ¬ OffLine η q (v-backwardKick v w n-z)) :
    w ∈ narrowBand n (inner ℝ v n - inner ℝ (v-z) e / inner ℝ n e) (η/ρ) := by
  have hu := lineProjection he hq h
  rw [backwardKick,if_pos hg,kick,sub_right_comm,inner_sub_left,real_inner_smul_left] at hu
  simp only [inner_sub_left] at hu
  have hne := (abs_pos.mp (hρ.trans_le hn))
  change |inner ℝ w n - (inner ℝ v n - inner ℝ (v-z) e / inner ℝ n e)| ≤ η/ρ
  rw [le_div_iff₀ hρ]
  refine (mul_le_mul_of_nonneg_left hn (abs_nonneg _)).trans ?_
  rw [← abs_mul,show (inner ℝ w n - (inner ℝ v n - inner ℝ (v-z) e / inner ℝ n e)) * inner ℝ n e =
    inner ℝ (v-z) e - (inner ℝ v n-inner ℝ w n)*inner ℝ n e by field_simp; ring]
  simpa only [inner_sub_left] using hu.le
end P23081
