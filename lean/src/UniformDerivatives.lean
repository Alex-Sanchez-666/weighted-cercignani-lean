import SchwartzFamily
open MeasureTheory Real Filter Topology
open scoped ContDiff SchwartzMap
namespace P23081

theorem schwartzLineBound (f g : 𝓢(R3, ℝ)) (k n : ℕ) :
    ∃ C : ℝ, ∀ e : ℝ, |e| ≤ 1 →
      Integrable (fun x => ‖x‖^k * ‖iteratedFDeriv ℝ n (⇑(f + e • g)) x‖) ∧
      (∫ x, ‖x‖^k * ‖iteratedFDeriv ℝ n (⇑(f + e • g)) x‖) ≤ C := by
  let u := fun (s : 𝓢(R3, ℝ)) x => ‖x‖^k * ‖iteratedFDeriv ℝ n s x‖
  have hi (s) : Integrable (u s) := SchwartzMap.integrable_pow_mul_iteratedFDeriv volume s k n
  refine ⟨∫ x, u f x + u g x,fun e he => ⟨hi _,integral_mono (hi _) (show Integrable (fun x => u f x + u g x) from (hi f).add (hi g)) ?_⟩⟩
  intro x
  refine (SchwartzMap.decay_add_le_aux k n f (e • g) x).trans (add_le_add le_rfl ?_)
  change ‖x‖^k * ‖iteratedFDeriv ℝ n (e • ⇑g) x‖ ≤ u g x
  rw [SchwartzMap.decay_smul_aux,Real.norm_eq_abs,mul_assoc]
  exact mul_le_of_le_one_left (by positivity) he

theorem schwartzLineSquare (f g : 𝓢(R3, ℝ)) (n : ℕ) :
    ∃ C : ℝ, ∀ e : ℝ, |e| ≤ 1 →
      Integrable (fun x => ‖iteratedFDeriv ℝ n (⇑(f + e • g)) x‖^2) ∧
      (∫ x, ‖iteratedFDeriv ℝ n (⇑(f + e • g)) x‖^2) ≤ C := by
  let p : Seminorm ℝ 𝓢(R3, ℝ) := SchwartzMap.seminorm ℝ 0 n
  obtain ⟨C,hC⟩ := schwartzLineBound f g 0 n
  simp only [pow_zero,one_mul] at hC
  refine ⟨(p f + p g)*C,fun e he => ?_⟩
  let u := fun x => ‖iteratedFDeriv ℝ n (⇑(f + e • g)) x‖
  have hb (x) : u x ≤ p f + p g := by
    refine (SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ _ _ x).trans
      ((map_add_le_add p f (e • g)).trans (add_le_add le_rfl ?_))
    rw [map_smul_eq_mul,Real.norm_eq_abs]
    exact mul_le_of_le_one_left (apply_nonneg _ _) he
  obtain ⟨hi,hv⟩ := hC e he
  have hh (x) : u x ^ 2 ≤ (p f+p g)*u x := by
    rw [sq]; exact mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _)
  have hj : Integrable (fun x => u x ^ 2) := by
    refine (hi.const_mul (p f+p g)).mono' (hi.aestronglyMeasurable.pow 2) ?_
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact hh x
  refine ⟨hj,(integral_mono hj (hi.const_mul _) hh).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hv (add_nonneg (apply_nonneg _ _) (apply_nonneg _ _))

theorem SphereWitness.uniformBounds {k a b : ℝ} {g : ℝ → ℝ} (hw : SphereWitness k a b g)
    (j n : ℕ) : ∃ C D : ℝ, ∀ e : ℝ, |e| ≤ 1 →
      Integrable (fun x => ‖x‖^j * ‖density g e x‖) ∧
      (∫ x, ‖x‖^j * ‖density g e x‖) ≤ C ∧
      Integrable (fun x => ‖iteratedFDeriv ℝ n (density g e) x‖^2) ∧
      (∫ x, ‖iteratedFDeriv ℝ n (density g e) x‖^2) ≤ D := by
  obtain ⟨C,hC⟩ := schwartzLineBound schwartzMaxwell (tangentDensity hw.1 hw.2.1) j 0
  obtain ⟨D,hD⟩ := schwartzLineSquare schwartzMaxwell (tangentDensity hw.1 hw.2.1) n
  refine ⟨C,D,fun e he => ?_⟩
  have hu : density g e = ⇑(schwartzMaxwell + e • tangentDensity hw.1 hw.2.1) :=
    (funext (schwartzDensityApply hw.1 hw.2.1 e)).symm
  rw [hu]
  simp only [norm_iteratedFDeriv_zero] at hC
  exact ⟨(hC e he).1,(hC e he).2,hD e he⟩
end P23081
