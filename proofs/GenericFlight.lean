import ContactElimination
open MeasureTheory Set Filter
namespace P23081
variable {N : ℕ} {d : ℝ}

theorem contactDrift (z : GasTuple N) (i j : Fin N) (t : ℝ) :
    drift (fun k => (z k).1) (fun k => (z k).2) t i -
      drift (fun k => (z k).1) (fun k => (z k).2) t j =
        sepX i j z + t • sepV i j z := by
  unfold drift sepX sepV; module

theorem genericFlight (hd : 0 < d) (N : ℕ) :
    ∀ᵐ z ∂sample (volume : Measure GasState) N, ∀ t : ℝ,
      ¬ SingularContact d (drift (fun k => (z k).1) (fun k => (z k).2) t) (fun k => (z k).2) := by
  have hg : ∀ᵐ z ∂sample volume N, ∀ i j, i ≠ j → grazingEq d i j z ≠ 0 := by
    simp only [ae_all_iff]
    exact fun i j hij => grazingAvoid d i j hd hij
  have hs : ∀ᵐ z ∂sample volume N, ∀ i j a b, a ≠ b → ¬ (a = i ∧ b = j) →
      ¬ (a = j ∧ b = i) → simultaneousEq d i j a b z ≠ 0 := by
    simp only [ae_all_iff]
    exact fun i j a b => simultaneousAvoid d i j a b hd
  filter_upwards [hg,hs] with z hz hu
  rintro t ⟨i,j,hij,he,h⟩
  rw [contactDrift] at he
  rcases h with ht | ⟨a,b,hab,h₁,h₂,hc⟩
  · rw [contactDrift] at ht
    exact hz i j hij (grazingVanish d i j z t he ht)
  rw [contactDrift] at hc
  exact hu i j a b hab h₁ h₂ (commonRoot (contactQuadratic i j z he) (contactQuadratic a b z hc))

theorem sectorEmbedding (n : ℕ) : MeasurableEmbedding (Sigma.mk n : Sector n → Cloud) := by
  refine ⟨fun _ _ h => sigma_mk_injective h,sectorMeas n,?_⟩
  intro s hs
  rw [Sigma.instMeasurableSpace,MeasurableSpace.measurableSet_iInf]
  intro m
  by_cases he : n = m
  · subst m
    change MeasurableSet ((Sigma.mk n : Sector n → Cloud) ⁻¹' (Sigma.mk n '' s))
    rw [preimage_image_eq _ sigma_mk_injective]; exact hs
  have hx : (Sigma.mk m : Sector m → Cloud) ⁻¹' (Sigma.mk n '' s) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro x ⟨y,_,hy⟩
    exact he (congrArg Sigma.fst hy)
  change MeasurableSet ((Sigma.mk m : Sector m → Cloud) ⁻¹' (Sigma.mk n '' s))
  rw [hx]; exact MeasurableSet.empty

theorem packEmbedding (n : ℕ) : MeasurableEmbedding (packSector n) := by
  let e : GasTuple n ≃ᵐ Sector n :=
    { toFun := fun z => (fun i => (z i).1,fun i => (z i).2)
      invFun := zipPhase n
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      measurable_toFun := by change Measurable (fun z : GasTuple n => ((fun i => (z i).1),fun i => (z i).2)); fun_prop
      measurable_invFun := zipMeas n }
  exact (sectorEmbedding n).comp e.measurableEmbedding
end P23081
