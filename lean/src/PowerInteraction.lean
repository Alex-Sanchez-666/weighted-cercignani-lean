import PhysicalExample
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {ν γ : ℝ}

def forwardKernel (hg : -(3:ℝ) < γ) (hn : 0 ≤ ν) (hu : ν < 2) : P23081.Kernel where
  γ := γ
  soft := hg
  b := forwardPower ν
  meas := by unfold forwardPower; fun_prop
  pos := fun _ ht => Real.rpow_nonneg ht.1.le _
  angular := forward_integrable hn hu
  active := by
    have hh : ∀ᵐ θ ∂volume.restrict front, 0 ≤ θ^2 * folded (forwardPower ν) θ :=
      (ae_restrict_mem front_meas).mono fun _ ht => (forward_bounds hn ht).1.le
    rw [show Ioc (0:ℝ) (π/2) = front by rfl,
      integral_pos_iff_support_of_nonneg_ae hh (forward_integrable hn hu)]
    have hf : 0 < volume.restrict front front := by
      rw [Measure.restrict_apply front_meas,inter_self,front,Real.volume_Ioc]
      exact ENNReal.ofReal_pos.mpr (by linarith [pi_pos])
    exact hf.trans_le (measure_mono fun θ ht => (forward_bounds hn ht).1.ne')

theorem forward_law (hn : 0 ≤ ν) (hu : ν < 2) :
    PowerAngular 3 (foldDensity (forwardPower ν)) ν := by
  refine ⟨kernel_angular (forwardKernel (γ:=0) (by norm_num) hn hu),⟨hn,hu⟩,
    1,2/π,2,zero_lt_one,le_rfl,by positivity,by norm_num,?_⟩
  intro θ ht
  simpa only [polarWeight,foldDensity,folded,show 3-2=1 by decide,pow_one]
    using forward_polar hn (interval_front le_rfl ht)

theorem model_interaction :
    ∃ K : P23081.Kernel, K.γ = -3/2 ∧ K.b = (fun θ => θ^((-5:ℝ)/2)) ∧
      PowerAngular 3 (foldDensity K.b) (1/2) ∧ K.γ + 1/2 = -1 := by
  refine ⟨forwardKernel (γ:= -3/2) (ν:=1/2) (by norm_num) (by norm_num) (by norm_num),
    rfl,?_,forward_law (by norm_num) (by norm_num),?_⟩
  · funext θ
    change θ^((-2:ℝ)-1/2) = _
    norm_num
  norm_num [forwardKernel]

end P23081.V3

