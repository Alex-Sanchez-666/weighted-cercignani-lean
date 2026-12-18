import ShellModel
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {b : ℝ → ℝ} {H₀ D₀ ν : ℝ}

lemma two_kinetic (d : ℕ) : -(d:ℝ) < 2 := by linarith [show (0:ℝ) ≤ d by positivity]

theorem Angular.finite_energy (ha : Angular d b) [IsFiniteMeasure (beta d b)]
    (h₀ : 0 < H₀) (hd : 0 < D₀) :
    Comparable (energyCeiling d (product 2 b) H₀ D₀) (fun s => (log s)⁻¹) := by
  have h : MonotoneOn log (Ici 1) ∧ ∀ᶠ s in atTop, 1 ≤ log s := by
    simpa using log_model (show (0:ℝ) ≤ 1 by norm_num)
  exact ha.energy_model (two_kinetic d) h₀ hd (finite_log ha.second ha.nonzero)
    (ramp_at_two _) h.1 h.2

theorem PowerAngular.border_energy (ha : PowerAngular d b 0)
    (h₀ : 0 < H₀) (hd : 0 < D₀) :
    Comparable (energyCeiling d (product 2 b) H₀ D₀) (fun s => (log s ^ 2)⁻¹) := by
  have h : MonotoneOn (fun s => log s ^ 2) (Ici 1) ∧ ∀ᶠ s in atTop, 1 ≤ log s ^ 2 := by
    simpa using log_model (show (0:ℝ) ≤ 2 by norm_num)
  exact ha.energy_model (two_kinetic d) h₀ hd (log_at_zero ha) (ramp_at_two _) h.1 h.2

theorem PowerAngular.critical_energy (ha : PowerAngular d b ν) (hn : 0 < ν)
    (h₀ : 0 < H₀) (hd : 0 < D₀) :
    Comparable (energyCeiling d (product (2-ν) b) H₀ D₀) (fun _ => 1) := by
  have hg : -(d:ℝ) < 2-ν := by linarith [ha.range.2,show 0 ≤ (d:ℝ) by positivity]
  have hj := ha.measured hn log_shape
  rw [log_value] at hj
  have h : Comparable (ramp (2-ν-2) (power ν)) (fun _ => 1) := by
    have hu := ramp_power (2-ν-2) ν
    rw [show 2-ν-2+ν = 0 by ring,show power 0 = fun _ => 1 by ext x; simp [power]] at hu
    exact hu
  simpa using ha.energy_model hg h₀ hd hj h (fun _ _ _ _ _ => le_rfl)
    (Eventually.of_forall (fun _ => le_rfl))

end P23081.V3

