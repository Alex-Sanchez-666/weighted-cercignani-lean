import LogTight
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {b B : Kernel} {γ : ℝ} {P Q : ℝ → ℝ} {f : Vel d → ℝ}

lemma farMass_mono (f : Vel d → ℝ) (P : ℝ → ℝ) : Antitone (farMass P f) :=
  offBall_antitone _

lemma farMass_le {K R : ℝ} (hk : 0 ≤ K) (hR : 1 ≤ R)
    (hu : ∀ x : ℝ, R ≤ x → P x ≤ K*Q x) (f : Vel d → ℝ) :
    farMass P f R ≤ ENNReal.ofReal K * farMass Q f R := by
  rw [farMass,farMass,offBall,offBall,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono; intro v
  by_cases hv : R < ‖v‖
  · simp only [tailFn,indicator_of_mem (show v ∈ {x | R < ‖x‖} from hv),wt,
      max_eq_right (hR.trans hv.le),← mul_assoc,← ENNReal.ofReal_mul hk]
    exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (hu _ hv.le)) (zero_le _)
  · simp [tailFn,hv]

theorem TailSmall.weaken (ht : TailSmall B (farMass (d:=d) Q)) (h : Below P Q) :
    TailSmall B (farMass (d:=d) P) := by
  intro ε he
  obtain ⟨K,hK,hk⟩ := h
  obtain ⟨R,hR⟩ := eventually_atTop.mp hk
  obtain ⟨δ,hδ,hh⟩ := small_coefficient (ENNReal.ofReal_ne_top (r:=K)) he
  obtain ⟨r,hr,C,hC,hc⟩ := ht _ hδ
  refine ⟨max r R,le_max_of_le_left hr,ENNReal.ofReal K*C,by finiteness,?_⟩
  intro s hs H₀ f hf
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hs
  refine (farMass_le hK.le (hr.trans h₁) (fun x hx => hR x (h₂.trans hx)) f).trans
    ((mul_le_mul_of_nonneg_left (hc s h₁ hf) (zero_le _)).trans ?_)
  rw [mul_add,← mul_assoc]
  exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left le_self_add (zero_le _)).trans hh)

lemma energy_far (f : Vel d → ℝ) {R : ℝ} (hR : 1 ≤ R) :
    tailEnergy R f = farMass (power 2) f R := by
  apply lintegral_congr; intro v
  by_cases hv : R < ‖v‖
  · simp only [if_pos hv,tailFn,indicator_of_mem (show v ∈ {x | R < ‖x‖} from hv),wt,
      max_eq_right (hR.trans hv.le),power,Real.rpow_two,dens,ENNReal.ofReal_mul (sq_nonneg _)]
  · simp [tailFn,hv]

theorem AngularFamily.energy_tight (a : AngularFamily d b) (hA : Profile (rawA d b γ))
    (hK : Profile (rawK d b γ)) (hs : Below (power 2) (rawK d b γ)) :
    TailSmall (coupled γ b) (fun (f : Vel d → ℝ) R => tailEnergy R f) := by
  intro ε he
  obtain ⟨R,hR,C,hC,hc⟩ := ((a.k_tight hA hK).weaken hs) _ he
  refine ⟨R,hR,C,hC,?_⟩
  intro r hr H₀ f hf
  dsimp only
  rw [energy_far f (hR.trans hr)]
  exact hc _ hr hf

theorem Profile.shift_cmp {P : ℝ → ℝ} (h : Profile P) : Comparable P (fun x => P (1+x)) := by
  obtain ⟨C,hC,hc⟩ := h.comp
  constructor
  · refine ⟨C,by linarith,?_⟩
    filter_upwards [eventually_ge_atTop (1:ℝ)] with r hr
    exact hc r (1+r) hr (by linarith) (by linarith) (by linarith)
  · refine ⟨C,by linarith,?_⟩
    filter_upwards [eventually_ge_atTop (1:ℝ)] with r hr
    exact hc (1+r) r (by linarith) hr (by linarith) (by linarith)

theorem Angular.energy_tight {g : ℝ → ℝ} (h : Angular d g)
    (hs : Below (power 2) (K (beta d g) γ)) :
    TailSmall (product γ g) (fun (f : Vel d → ℝ) R => tailEnergy R f) :=
  h.family.energy_tight (h.profiles γ).1 (h.profiles γ).2 (hs.trans (h.profiles γ).2.shift_cmp.2)

theorem Angular.k_tight {g : ℝ → ℝ} (h : Angular d g) (γ : ℝ) :
    TailSmall (product γ g) (farMass (d:=d) (K (beta d g) γ)) :=
  (h.family.k_tight (h.profiles γ).1 (h.profiles γ).2).weaken (h.profiles γ).2.shift_cmp.2

end P23081.V3

