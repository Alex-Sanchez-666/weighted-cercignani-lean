import StretchedSupply
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {a η ρ δ B A R : ℝ}

structure Room (a η ρ δ B A : ℝ) : Prop where
  pos : 0 < δ
  less : A < ρ
  cap : η = 2 → ρ < 1/2
  near : A = a*(1+δ)^η
  far : B = 1 + a*(1+1/δ)^η

lemma choose_room (_ha : 0 < a) (hu : η = 2 → a < 1/2) :
    ∃ ρ δ B A, Room a η ρ δ B A := by
  obtain ⟨ρ,hρ,hcap⟩ : ∃ ρ : ℝ, a < ρ ∧ (η = 2 → ρ < 1/2) := by
    by_cases h : η = 2
    · obtain ⟨ρ,hl,hr⟩ := exists_between (hu h)
      exact ⟨ρ,hl,fun _ => hr⟩
    exact ⟨a+1,by linarith,fun h' => (h h').elim⟩
  have hc : ContinuousAt (fun δ : ℝ => a*(1+δ)^η) 0 := by
    fun_prop (disch:=norm_num)
  have hh := hc.tendsto.eventually (gt_mem_nhds (show
    (fun δ : ℝ => a*(1+δ)^η) 0 < ρ by simpa using hρ))
  obtain ⟨δ,hδ,ht⟩ := ((show ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ from self_mem_nhdsWithin).and
    (hh.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨ρ,δ,1+a*(1+1/δ)^η,_,hδ,ht,hcap,rfl,rfl⟩

lemma Room.posA (h : Room a η ρ δ B A) (ha : 0 < a) : 0 < A := by
  have := h.pos
  rw [h.near]; positivity

lemma Room.posB (h : Room a η ρ δ B A) (ha : 0 < a) : 0 < B := by
  have := h.pos
  rw [h.far]; positivity

lemma Room.shift (h : Room a η ρ δ B A) (ha : 0 < a) (he : 0 < η)
    {u : Vel d} (hu : ‖u‖ = R) (v : Vel d) :
    a*‖v‖^η + -B*(max 1 ‖v-u‖)^η ≤ A*R^η + -1*(max 1 ‖v-u‖)^η := by
  have hr : 0 ≤ R := hu ▸ norm_nonneg u
  have hδ := h.pos
  have hs := norm_le_norm_sub_add v u
  rw [hu] at hs
  rw [h.far]
  have h₁ := h.posA ha
  rcases le_total ‖v-u‖ (δ*R) with hx|hx
  · have hi := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg v)
      (show ‖v‖ ≤ (1+δ)*R by linarith) he.le) ha.le
    rw [Real.mul_rpow (by positivity) hr,← mul_assoc,← h.near] at hi
    linarith only [hi,show 0 ≤ a*(1+1/δ)^η*(max 1 ‖v-u‖)^η by positivity]
  · have hv : R ≤ 1/δ * ‖v-u‖ := by
      rw [div_mul_eq_mul_div,le_div_iff₀ hδ]; linarith
    have h₂ := mul_le_mul_of_nonneg_left (le_max_right 1 ‖v-u‖)
      (show 0 ≤ 1+1/δ by positivity)
    have hi := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg v)
      (show ‖v‖ ≤ (1+1/δ)*max 1 ‖v-u‖ by linarith) he.le) ha.le
    rw [Real.mul_rpow (by positivity) (by positivity)] at hi
    linarith only [hi,show 0 ≤ A*R^η by positivity]

end P23081.V3

