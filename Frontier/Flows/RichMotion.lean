/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.RichForbidden
public import Directions.Occupancy.STRich

/-!
# The group of real homotheties and translations of the plane
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Directions.BandGap.Lift.Rich

variable {A X P Q U : Finset ℂ} {K n L M C B s b t u : ℕ} {d x y : ℂ}

@[ext]
structure Motion where
  scale : ℝ
  offset : ℂ
  nz : scale ≠ 0

namespace Motion

instance : One Motion := ⟨⟨1,0,one_ne_zero⟩⟩

instance : Mul Motion := ⟨fun g h =>
  ⟨g.scale*h.scale,g.scale • h.offset + g.offset,mul_ne_zero g.nz h.nz⟩⟩

instance : Inv Motion := ⟨fun g =>
  ⟨g.scale⁻¹,-g.scale⁻¹ • g.offset,inv_ne_zero g.nz⟩⟩

@[simp] theorem scale_one : (1 : Motion).scale = 1 := rfl

@[simp] theorem offset_one : (1 : Motion).offset = 0 := rfl

@[simp] theorem scale_mul (g h : Motion) : (g*h).scale = g.scale*h.scale := rfl

@[simp] theorem offset_mul (g h : Motion) :
    (g*h).offset = g.scale • h.offset + g.offset := rfl

@[simp] theorem scale_inv (g : Motion) : g⁻¹.scale = g.scale⁻¹ := rfl

@[simp] theorem offset_inv (g : Motion) : g⁻¹.offset = -g.scale⁻¹ • g.offset := rfl

instance : Group Motion where
  mul_assoc g h k := by ext1 <;> simp [mul_assoc,mul_smul,smul_add,add_assoc]
  one_mul g := by ext1 <;> simp
  mul_one g := by ext1 <;> simp
  inv_mul_cancel g := by ext1 <;> simp [g.nz]

def act (g : Motion) (x : ℂ) := g.scale • x + g.offset

theorem act_mul (g h : Motion) (x : ℂ) :
    (g*h).act x = g.act (h.act x) := by simp [act,mul_smul,smul_add,add_assoc]

@[simp] theorem act_one (x : ℂ) : (1 : Motion).act x = x := by simp [act]

theorem injective (g : Motion) : Function.Injective g.act :=
  fun _ _ h => smul_right_injective ℂ g.nz (add_right_cancel h)

def shift (x : ℂ) : Motion := ⟨1,x,one_ne_zero⟩

@[simp] theorem scale_shift (x : ℂ) : (shift x).scale = 1 := rfl

@[simp] theorem offset_shift (x : ℂ) : (shift x).offset = x := rfl

@[simp] theorem shift_add (x y : ℂ) : shift (x+y) = shift x * shift y := by
  ext1 <;> simp [add_comm]

@[simp] theorem shift_zero : shift 0 = 1 := rfl

theorem shift_injective : Function.Injective shift :=
  fun _ _ h => congrArg offset h

theorem eq_shift {g : Motion} (h : g.scale = 1) : shift g.offset = g :=
  Motion.ext h.symm rfl

theorem conjugate (g : Motion) (x : ℂ) :
    g * shift x * g⁻¹ = shift (g.scale • x) := by
  rw [mul_inv_eq_iff_eq_mul]
  ext1 <;> simp [add_comm]

theorem commutator (g h : Motion) :
    g*h*(h*g)⁻¹ = shift (g.scale • h.offset + g.offset -
      (h.scale • g.offset + h.offset)) := by
  rw [mul_inv_eq_iff_eq_mul]
  ext1 <;> simp [mul_comm]

end Motion

end Directions.BandGap.Lift.Rich
