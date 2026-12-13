import PartnerExists
open MeasureTheory Real Set Filter
namespace P23081
variable {g : R3 → ℝ} {x y : R3}

open Metric Topology
structure CompactFamily (F : ℕ → SpinDomain → ℝ) : Prop where
  equi : Equicontinuous F
  bound : ∀ p, ∃ B : ℝ, ∀ n, |F n p| ≤ B

theorem CompactFamily.sub {F G : ℕ → SpinDomain → ℝ} (hf : CompactFamily F)
    (hg : CompactFamily G) : CompactFamily (fun n p => F n p - G n p) := by
  constructor
  · intro p
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    obtain ⟨δ,hδ,hf'⟩ := Metric.equicontinuousAt_iff.mp (hf.equi p) (ε/2) (by positivity)
    obtain ⟨η,hη,hg'⟩ := Metric.equicontinuousAt_iff.mp (hg.equi p) (ε/2) (by positivity)
    refine ⟨min δ η,lt_min hδ hη,?_⟩
    intro q hq n
    obtain ⟨ha,hb⟩ := lt_min_iff.mp hq
    exact (dist_sub_sub_le _ _ _ _).trans_lt (by linarith [hf' q ha n,hg' q hb n])
  intro p
  obtain ⟨A,ha⟩ := hf.bound p
  obtain ⟨B,hb⟩ := hg.bound p
  exact ⟨A+B,fun n => (abs_sub _ _).trans (add_le_add (ha n) (hb n))⟩

theorem CompactFamily.add {F G : ℕ → SpinDomain → ℝ} (hf : CompactFamily F)
    (hg : CompactFamily G) : CompactFamily (fun n p => F n p + G n p) := by
  have hz : CompactFamily (fun _ _ => 0) :=
    ⟨by intro p; rw [Metric.equicontinuousAt_iff]; exact fun ε he => ⟨1,one_pos,fun _ _ _ => by simpa⟩,
      fun _ => ⟨0,fun _ => by simp⟩⟩
  simpa using hf.sub (hz.sub hg)

theorem spinFamily {ρ : R3 → ℝ} (h : PartnerWeight ρ)
    {k : ℝ} {f : ℕ → R3 → ℝ} (hf : ∀ n, EnergyUnit k (f n)) :
    ∃ u : R3 → ℝ, Continuous u ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ S : Set R3, IsCompact S →
        TendstoUniformlyOn (fun n => spinApprox ρ (f (φ n))) u atTop S := by
  have hh {A : VelocityMap} (ha : Mixes A) :
      CompactFamily (fun n => ha.average ρ (f n)) := by
    refine ⟨ha.equicontinuous h.cont h.compact hf,?_⟩
    intro p
    obtain ⟨B,hB⟩ := ha.pointBound h.cont h.compact k p
    exact ⟨B,fun n => hB _ (hf n)⟩
  have he := (((hh mixesPlusPlus).add (hh mixesMinusPlus)).add (hh mixesMinus)).sub
    ((hh mixesZero).add (hh mixesZero))
  obtain ⟨u,φ,hφ,hu⟩ := velocityAscoli he.equi he.bound
  let J := fun x : R3 => (x,(0:R3))
  have hj : Continuous J := continuous_id.prodMk continuous_const
  refine ⟨u ∘ J,u.continuous.comp hj,φ,hφ,?_⟩
  intro S hs
  have ht := ((hu (J '' S) (hs.image hj)).comp J).mono (subset_preimage_image J S)
  unfold spinApprox
  simpa only [Function.comp_def,J,two_mul] using ht
end P23081
