import RayNull
open MeasureTheory Set Filter Polynomial
namespace P23081
variable {N : ℕ} {f g : GasTuple N → ℝ}

theorem RayPoly.mul (hf : RayPoly f) (hg : RayPoly g) : RayPoly (fun z => f z*g z) := by
  intro a b
  obtain ⟨p,hp⟩ := hf a b
  obtain ⟨q,hq⟩ := hg a b
  exact ⟨p*q,fun t => by simp only [eval_mul,hp,hq]⟩

theorem RayPoly.sub (hf : RayPoly f) (hg : RayPoly g) : RayPoly (fun z => f z-g z) := by
  intro a b
  obtain ⟨p,hp⟩ := hf a b
  obtain ⟨q,hq⟩ := hg a b
  exact ⟨p-q,fun t => by simp only [eval_sub,hp,hq]⟩

theorem rayConst (c : ℝ) : RayPoly (fun _ : GasTuple N => c) :=
  fun _ _ => ⟨C c, fun _ => by simp only [eval_C]⟩

def RayLinear (u : GasTuple N → R3) : Prop := ∀ a b (t : ℝ), u (a+t • b) = u a + t • u b

theorem RayLinear.dot {u v : GasTuple N → R3} (hu : RayLinear u) (hv : RayLinear v) :
    RayPoly (fun z => inner ℝ (u z) (v z)) := by
  intro a b
  refine ⟨C (inner ℝ (u a) (v a)) + X*C (inner ℝ (u b) (v a) + inner ℝ (u a) (v b))
    + X^2*C (inner ℝ (u b) (v b)),fun t => ?_⟩
  simp only [hu a b t,hv a b t,inner_add_left,inner_add_right,real_inner_smul_left,
    real_inner_smul_right,eval_add,eval_mul,eval_pow,eval_X,eval_C]
  ring

noncomputable section
variable (i j : Fin N)
def sepX (z : GasTuple N) := (z i).1-(z j).1
def sepV (z : GasTuple N) := (z i).2-(z j).2
def qa (z : GasTuple N) := inner ℝ (sepV i j z) (sepV i j z)
def qb (z : GasTuple N) := 2*inner ℝ (sepV i j z) (sepX i j z)
def qc (d : ℝ) (z : GasTuple N) := inner ℝ (sepX i j z) (sepX i j z)-d^2

theorem rayX : RayLinear (sepX i j) := by
  intro a b t
  simp only [sepX,Pi.add_apply,Pi.smul_apply,Prod.fst_add,Prod.smul_fst]
  module

theorem rayV : RayLinear (sepV i j) := by
  intro a b t
  simp only [sepV,Pi.add_apply,Pi.smul_apply,Prod.snd_add,Prod.smul_snd]
  module

theorem rayA : RayPoly (qa i j) := (rayV i j).dot (rayV i j)
theorem rayB : RayPoly (qb i j) := (rayConst 2).mul ((rayV i j).dot (rayX i j))
theorem rayC (d : ℝ) : RayPoly (qc i j d) := ((rayX i j).dot (rayX i j)).sub (rayConst _)

theorem contactQuadratic {d t : ℝ} (z : GasTuple N)
    (h : d = ‖sepX i j z + t • sepV i j z‖) :
    qa i j z*t^2 + qb i j z*t + qc i j d z = 0 := by
  have he := congrArg (fun a : ℝ => a^2) h
  simp only [norm_add_sq_real,real_inner_smul_right,real_inner_comm (sepV i j z),
    norm_smul,mul_pow,Real.norm_eq_abs,sq_abs] at he
  unfold qa qb qc
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
  linarith
end
end P23081
