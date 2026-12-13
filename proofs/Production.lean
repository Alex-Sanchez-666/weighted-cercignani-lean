import Scattering
open MeasureTheory Real Set Filter Topology
open scoped ContDiff
namespace P23081

theorem balance (x y : R3) (t p : ℝ) :
    M (x + shift (x-y) t p) * M (y - shift (x-y) t p) = M x * M y := by
  unfold M gaussian
  rw [mul_mul_mul_comm,← exp_add,mul_mul_mul_comm (√(2/π)/(4*π)) (exp (-(‖x‖^2/2))),← exp_add]
  congr 2
  linarith [elastic_energy x y t p]

noncomputable def D (K : Kernel) (f : R3 → ℝ) :=
  ∫ z : Phase, ‖z.1.1-z.1.2‖^K.γ * folded K.b z.2.1 *
    diss (f z.1.1 * f z.1.2) (f (z.1.1+jump z) * f (z.1.2-jump z)) ∂base

theorem ae_angle : ∀ᵐ z ∂base, z.2.1 ∈ Ioc (0:ℝ) (π/2) := by
  unfold base angles
  exact Measure.quasiMeasurePreserving_snd.ae
    (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc))

theorem diss_scale {c : ℝ} (hc : c ≠ 0) (a b : ℝ) :
    diss (c*a) (c*b) = c * diss a b := by
  unfold diss
  rw [mul_div_mul_left _ _ hc]
  ring

theorem production_eq (K : Kernel) (g : ℝ → ℝ) (ε : ℝ) :
    D K (density g ε) = P (boltzmann K).scatter g ε := by
  let p := fun x : R3 => 1 + ε*liftG g x
  let F := fun z : Phase => diss (p z.1.1 * p z.1.2) (p (z.1.1+jump z) * p (z.1.2-jump z))
  change D K (density g ε) = ∫ z, F z ∂collisionMeasure K
  unfold D collisionMeasure
  rw [integral_withDensity_eq_integral_toReal_smul (weight_meas K).ennreal_ofReal
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)) F]
  apply integral_congr_ae
  filter_upwards [ae_angle] with z hz
  have he : M (z.1.1+jump z) * M (z.1.2-jump z) = M z.1.1*M z.1.2 := balance _ _ _ _
  rw [ENNReal.toReal_ofReal (weight_nonneg K z),smul_eq_mul,weight,abs_of_nonneg (folded_pos K hz)]
  change _ * diss (M z.1.1*p z.1.1 * (M z.1.2*p z.1.2))
    (M (z.1.1+jump z)*p (z.1.1+jump z) * (M (z.1.2-jump z)*p (z.1.2-jump z))) = _
  rw [mul_mul_mul_comm (M z.1.1) (p z.1.1),
    mul_mul_mul_comm (M (z.1.1+jump z)) (p (z.1.1+jump z)),he,
    diss_scale (mul_pos (Mpos _) (Mpos _)).ne']
  unfold F
  ring

theorem simultaneousFailure (k : ℝ) (h0 : k ≠ 0) (h1 : k ≠ 1) (h2 : k ≠ 2) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ (liftG g) ∧
      Function.support (liftG g) ⊆ {x | 1 < ‖x‖ ∧ ‖x‖ < 2} ∧
      (∀ ε : ℝ, (∫ u : R3, (density g ε u - M u) • v k (speed u)) =
        ε • vec 0 0 1 0 (c₄ k) 0 ∧ (∫ u : R3, (density g ε u - M u) • u) = 0) ∧
      (∀ᶠ ε in 𝓝[>] (0:ℝ), (∀ u, M u/2 ≤ density g ε u ∧ density g ε u ≤ 3*M u/2) ∧
        ε ≤ entropy3 g (k-2) ε ∧ ε ≤ entropy3 g k ε) ∧
      ∀ K : Kernel, ∀ q ∈ ({k-2,k} : Set ℝ),
        Tendsto (fun ε => D K (density g ε) / entropy3 g q ε) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  obtain ⟨g,hg,hs,hm,hw,_⟩ := maxwellCounterexample base k h0 h1 h2
  obtain ⟨ht,hu⟩ := liftSmooth g hg hs
  refine ⟨g,ht,hu,?_,?_,?_⟩
  · intro ε
    exact ⟨by rw [moment_polar k ε g hs,hm],momentum g ε⟩
  · filter_upwards [hw] with ε he
    rw [entropy_polar g hs,entropy_polar g hs]
    refine ⟨?_,he.2⟩
    intro u
    obtain ⟨ha,hb⟩ := he.1 (speed u)
    unfold density liftG
    constructor <;> nlinarith [Mpos u]
  intro K q hq
  simp_rw [production_eq,entropy_polar g hs]
  obtain ⟨C,hC⟩ := quadratic (boltzmann K).scatter g hg hs
  apply ratio _ _ C hC
  filter_upwards [hw] with ε he
  simp only [mem_insert_iff,mem_singleton_iff] at hq
  rcases hq with rfl|rfl
  · exact he.2.1
  · exact he.2.2
end P23081
