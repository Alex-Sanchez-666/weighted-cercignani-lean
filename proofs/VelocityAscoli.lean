import SpinSupport
import Mathlib.Topology.UniformSpace.Ascoli
open MeasureTheory Real Set Filter
namespace P23081
variable {g : R3 → ℝ} {x y : R3}

open Topology Metric
abbrev SpinDomain := R3 × R3

theorem velocityAscoli {F : ℕ → SpinDomain → ℝ} (he : Equicontinuous F)
    (hb : ∀ p, ∃ B : ℝ, ∀ n, |F n p| ≤ B) :
    ∃ f : C(SpinDomain,ℝ), ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ S : Set SpinDomain, IsCompact S → TendstoUniformlyOn (F ∘ φ) f atTop S := by
  let G : ℕ → C(SpinDomain,ℝ) := fun n => ⟨F n,he.continuous n⟩
  have hc : IsCompact (closure (range G)) := by
    let H := fun g : C(SpinDomain,ℝ) => (g : SpinDomain → ℝ)
    haveI : T2Space (UniformOnFun SpinDomain ℝ {K | IsCompact K}) :=
      UniformOnFun.t2Space_of_covering (eq_univ_iff_forall.mpr fun x =>
        mem_sUnion_of_mem (mem_singleton x) isCompact_singleton)
    apply ArzelaAscoli.isCompact_closure_of_isClosedEmbedding (F := H)
      (𝔖 := {K | IsCompact K}) (fun _ h => h)
      ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isClosedEmbedding
    · intro K _
      let j := fun g : range G => g.property.choose
      have hh : H ∘ (Subtype.val : range G → _) = F ∘ j := by
        funext g
        exact congrArg H g.property.choose_spec.symm
      rw [hh]
      exact (he.comp j).equicontinuousOn K
    intro K _ p _
    obtain ⟨B,hB⟩ := hb p
    refine ⟨Icc (-B) B,isCompact_Icc,?_⟩
    rintro _ ⟨n,rfl⟩
    exact abs_le.mp (hB n)
  obtain ⟨f,_,φ,hφ,hf⟩ := hc.tendsto_subseq (x := G) fun n => subset_closure (mem_range_self n)
  exact ⟨f,φ,hφ,ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp hf⟩
end P23081
