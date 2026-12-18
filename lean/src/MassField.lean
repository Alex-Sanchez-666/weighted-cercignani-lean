import StrongCompact
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

def field2 {E : Type*} (u : E → ℝ) (x : E) := ENNReal.ofReal ((u x)^2)

@[fun_prop] theorem field2_meas {E : Type*} [MeasurableSpace E] {u : E → ℝ} (h : Measurable u) :
    Measurable (field2 u) := (h.pow_const _).ennreal_ofReal

lemma field2_tensor (f g : Vel d → ℝ) (p : Phase d) :
    field2 (tensor2 f g) p = field2 f p.1 * field2 g p.2 := by
  simp only [field2,tensor2,mul_pow,ENNReal.ofReal_mul (sq_nonneg _)]

lemma field2_root {H₀ : ℝ} {f : Vel d → ℝ} (hf : Gas H₀ f) :
    field2 (root f) = dens f := by
  ext x; simp [field2,root,sq_sqrt (hf.pos x),dens]

lemma gas_tight {H₀ : ℝ} {f : ℕ → Vel d → ℝ} (hf : ∀ n, Gas H₀ (f n)) :
    Tight2 (fun n => root (f n)) := by
  intro ε he
  have ht : Tendsto (fun x : ℝ => ENNReal.ofReal ((d:ℝ)/x^2)) atTop (𝓝 0) := by
    simpa only [comp_def,ENNReal.ofReal_zero] using (ENNReal.continuous_ofReal.tendsto _).comp
      ((tendsto_const_nhds (x:=(d:ℝ))).div_atTop (tendsto_pow_atTop (by norm_num : 2 ≠ 0)))
  obtain ⟨R,hR,hh⟩ := ((eventually_ge_atTop 1).and (ENNReal.tendsto_nhds_zero.mp ht _ he)).exists
  refine ⟨R,hR,Eventually.of_forall fun n => ?_⟩
  change offBall R (field2 (root (f n))) ≤ ε
  rw [field2_root (hf n)]
  exact ((hf n).chebyshev (by linarith : 0 < R)).trans hh

theorem compact_root {H₀ : ℝ} {f : ℕ → Vel d → ℝ} (hf : ∀ n, Gas H₀ (f n))
    (h : SpinClose (fun n => rootPair (f n))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v : Vel d → ℝ, SqInt v ∧
      Strong2 ((fun n => root (f n)) ∘ φ) v :=
  compact_square (u:=fun n => root (f n)) (fun n => (hf n).root_sq) (M:=1) (fun n => (hf n).root_mass.le)
    (gas_tight hf) (gas_translate hf h)

end P23081.V3

