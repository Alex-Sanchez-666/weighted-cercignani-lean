import FreePartition
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {γ H₀ a η M : ℝ} {b : Kernel} {p : ℝ → ℝ}

theorem AngularFamily.free_stable (h : AngularFamily d b) (hA : Profile (rawA d b γ))
    (hK : Profile (rawK d b γ)) (hk : Below (power 2) (rawK d b γ))
    (H₀ : ℝ) {C : ℝ≥0∞} {s : ℝ} (hc : C ≠ ⊤) (hr : RotationBound d s (coupled γ b) C) :
    StrongStable (fixedClass (coupled γ b) {f : Density d | Gas H₀ f}) (rawA d b γ) := by
  have hw := h.weighted_bound (Y:={f : Density d | Gas H₀ f}) (H₀:=H₀) hA (fun _ hf => hf)
  refine stability_from_split (γ:=s) (H₀:=H₀) (fun hx => hx.2) hc ?_ ?_ hA hw
    (h.free_partition hA hK hk hw)
  · intro B f hx
    rw [hx.1]
    exact hr
  · intro B f hx hd
    apply (h.energy_tight hA hK hk).lift (H₀:=H₀) (fun n => (hx n).2)
    simpa only [fun n => (hx n).1] using hd

lemma StrongStable.shift {P : ℝ → ℝ} {Y : Set (Density d)} (hp : Profile P)
    (h : StrongStable (fixedClass b Y) P) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f ∈ Y,
      normCost f (fun x => ENNReal.ofReal (P (1+x))) ≤ C * diss b f := by
  obtain ⟨A,hA,ha⟩ := hp.shift
  obtain ⟨K,hK,hk⟩ := h
  refine ⟨A*K,by finiteness,fun f hf => ?_⟩
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hk (B:=b) (f:=f) ⟨rfl,hf⟩) (zero_le _))
  rw [normCost,normCost,← lintegral_const_mul' _ _ hA]
  apply lintegral_mono; intro v
  simp only [weighted]
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (ha _ (norm_nonneg _)).1 (zero_le _)

theorem Angular.free_stable (h : Angular d p) (hs : Below (power 2) (K (beta d p) γ)) (H₀ : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {f : Vel d → ℝ}, Gas H₀ f →
      normCost f (fun x => ENNReal.ofReal (A (beta d p) γ x)) ≤ C * diss (product γ p) f := by
  obtain ⟨K,hK,hr⟩ := h.rotation γ
  obtain ⟨hA,hP⟩ := h.profiles γ
  have hh := h.family.free_stable hA hP (hs.trans hP.shift_cmp.2) H₀ hK hr
  obtain ⟨C,hC,hc⟩ := hh.shift hA
  exact ⟨C,hC,fun {f} hf => hc f hf⟩

theorem Angular.heavy_stability (h : Angular d p) (ha : 0 < a) (hη : 0 < η) (H₀ M γ : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {f : Vel d → ℝ}, expGas H₀ a η M f →
      normCost f (fun x => ENNReal.ofReal (A (beta d p) γ x)) ≤ C * diss (product γ p) f := by
  obtain ⟨K,hK,hr⟩ := h.rotation γ
  have hA := (h.profiles γ).1
  have hh := h.family.exp_stable hA ha hη H₀ M hK hr
  obtain ⟨C,hC,hc⟩ := hh.shift hA
  exact ⟨C,hC,fun {f} hf => hc f hf⟩

end P23081.V3

