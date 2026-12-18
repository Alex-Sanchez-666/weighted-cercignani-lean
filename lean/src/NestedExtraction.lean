import LocalSpinLimit
open MeasureTheory Real Set Filter
namespace P23081
variable {g : R3 → ℝ} {x y : R3}

open Topology

theorem nestedExtraction {X : Type} {P : ℕ → X → ℕ → ℝ}
    (hh : ∀ j : ℕ, ∀ φ : ℕ → ℕ, StrictMono φ →
      ∃ u, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Tendsto (fun n => P j u (φ (ψ n))) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ j, ∃ u, Tendsto (fun n => P j u (φ n)) atTop (𝓝 0) := by
  let Y := {φ : ℕ → ℕ // StrictMono φ}
  have he (j : ℕ) (φ : Y) : ∃ u, ∃ ψ : Y,
      Tendsto (fun n => P j u (φ.val (ψ.val n))) atTop (𝓝 0) := by
    obtain ⟨u,ψ,hψ,ht⟩ := hh j φ.val φ.property
    exact ⟨u,⟨ψ,hψ⟩,ht⟩
  choose u ψ ht using he
  let F : ℕ → Y := Nat.rec ⟨id,strictMono_id⟩
    (fun j φ => ⟨φ.val ∘ (ψ j φ).val,φ.property.comp (ψ j φ).property⟩)
  have hF (j n : ℕ) : (F (j+1)).val n = (F j).val ((ψ j (F j)).val n) := rfl
  have hs (i j : ℕ) (hij : i ≤ j) (n : ℕ) :
      ∃ m ≥ n, (F j).val n = (F i).val m := by
    induction hij generalizing n with
    | refl => exact ⟨n,le_rfl,rfl⟩
    | @step j hj ih =>
      obtain ⟨m,hm,he⟩ := ih ((ψ j (F j)).val n)
      exact ⟨m,((ψ j (F j)).property.id_le n).trans hm,he⟩
  refine ⟨fun n => (F n).val n,strictMono_nat_of_lt_succ (fun n => ?_),?_⟩
  · rw [hF]
    exact (F n).property ((Nat.lt_succ_self _).trans_le ((ψ n (F n)).property.id_le _))
  intro j
  refine ⟨u j (F j),Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp (ht j (F j)) ε hε)
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop (j+1)] with n hn hj
  obtain ⟨m,hm,he⟩ := hs _ _ hj n
  rw [he]
  exact hN m (hn.trans hm)
end P23081
