import SpinAverage
open MeasureTheory Real Set Filter
namespace P23081
variable {g : R3 → ℝ} {x y : R3}

open Metric Topology
variable {A : VelocityMap} {ρ : R3 → ℝ} {k : ℝ} {f : ℕ → R3 → ℝ}

theorem Mixes.continuousSlice (ha : Mixes A) (hr : Continuous ρ) (p : SpinDomain) :
    Continuous (ha.kernel ρ p.1 p.2) :=
  (ha.kernelContinuous hr).comp (continuous_const.prodMk continuous_id)

theorem Mixes.equicontinuous (ha : Mixes A) (hr : Continuous ρ) (ht : HasCompactSupport ρ)
    (hf : ∀ n, EnergyUnit k (f n)) :
    Equicontinuous (fun n => ha.average ρ (f n)) := by
  intro p
  rw [Metric.equicontinuousAt_iff]
  intro ε hε
  have hs := isCompact_closedBall p 1
  obtain ⟨W,hW,h⟩ := ha.bounds ht hs
  obtain ⟨B,hB,hb⟩ := velocityMass k hW
  let D := ε/(2*B)
  have hd : 0 < D := by unfold D; positivity
  have hu := (hs.prod hW).uniformContinuousOn_of_continuous
    (ha.kernelContinuous hr).continuousOn
  obtain ⟨δ,hδ,hh⟩ := Metric.uniformContinuousOn_iff.mp hu D hd
  refine ⟨min 1 δ,lt_min one_pos hδ,?_⟩
  intro q hq n
  have hp : p ∈ closedBall p 1 := mem_closedBall_self zero_le_one
  have hq' : q ∈ closedBall p 1 := (lt_min_iff.mp hq).1.le
  have hi (v : SpinDomain) : IntegrableOn (fun z => ha.kernel ρ v.1 v.2 z * f n z) W :=
    ((ha.continuousSlice hr v).mul (hf n).1).continuousOn.integrableOn_compact hW
  have he (z) (hz : z ∈ W) : |ha.kernel ρ p.1 p.2 z - ha.kernel ρ q.1 q.2 z| ≤ D := by
    rw [← Real.dist_eq]
    apply le_of_lt (hh (p,z) ⟨hp,hz⟩ (q,z) ⟨hq',hz⟩ ?_)
    rw [Prod.dist_eq,dist_self,dist_comm p q]; exact max_lt (lt_min_iff.mp hq).2 hδ
  rw [Real.dist_eq,h p hp,h q hq',← integral_sub (hi p) (hi q)]
  simp_rw [← sub_mul]
  refine lt_of_le_of_lt ((velocityTest hW (hf n) he).trans
    (mul_le_mul_of_nonneg_left (hb _ (hf n)) hd.le)) ?_
  unfold D
  rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
  nlinarith

theorem Mixes.compact (ha : Mixes A) (hr : Continuous ρ) (ht : HasCompactSupport ρ)
    (hf : ∀ n, EnergyUnit k (f n)) :
    ∃ u : C(SpinDomain,ℝ), ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ S : Set SpinDomain, IsCompact S →
        TendstoUniformlyOn (fun n => ha.average ρ (f (φ n))) u atTop S := by
  apply velocityAscoli (ha.equicontinuous hr ht hf)
  intro p
  obtain ⟨B,hB⟩ := ha.pointBound hr ht k p
  exact ⟨B,fun n => hB _ (hf n)⟩
end P23081
