import RestrictedSampling
import ParticleReadout
open MeasureTheory Real Set Filter
namespace P23081

theorem offDiagEmbedding {n : ℕ} (a : Fin n → ℝ) :
    (∑ e : Fin 2 ↪ Fin n, a (e 0)*a (e 1)) = P23081.offDiag a := by
  unfold P23081.offDiag
  rw [Finset.sum_sigma' (σ := fun _ : Fin n => Fin n)]
  refine Finset.sum_bij (fun e _ => ⟨e 0,e 1⟩) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro e _
    exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _,Finset.mem_erase.mpr
      ⟨e.injective.ne (by decide : (1 : Fin 2) ≠ 0),Finset.mem_univ _⟩⟩
  · intro e _ u _ he
    have h₀ : e 0 = u 0 := congrArg Sigma.fst he
    have h₁ : e 1 = u 1 := congrArg (fun p : Σ _ : Fin n, Fin n => p.2) he
    exact Function.Embedding.ext (Fin.forall_fin_two.mpr ⟨h₀,h₁⟩)
  · rintro ⟨i,j⟩ hij
    have hn : j ≠ i := (Finset.mem_erase.mp (Finset.mem_sigma.mp hij).2).1
    have hi : Function.Injective ![i,j] := by
      intro k l
      fin_cases k <;> fin_cases l <;> simp [hn,Ne.symm hn]
    exact ⟨⟨_,hi⟩,Finset.mem_univ _,rfl⟩

noncomputable def tupleStat {s : ℕ} (d : ℝ) (a : GasTuple s → ℝ) (z : Cloud) :=
  (d^2)^s * ∑ i : Fin s ↪ Fin z.1, a (picked i z.2)

theorem tupleStatMeas {s : ℕ} {a : GasTuple s → ℝ} (ha : Measurable a) (d : ℝ) :
    Measurable (tupleStat d a) := by
  apply cloudMeas
  intro n
  apply Measurable.const_mul
  refine Finset.measurable_fun_sum (f := fun (i : Fin s ↪ Fin n) (z : Sector n) => a (picked i z)) Finset.univ ?_
  intro i _
  exact ha.comp (show Measurable (picked i) by unfold picked; fun_prop)
end P23081
