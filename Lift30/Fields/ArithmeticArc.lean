/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Fields.ArithmeticFrequency

/-!
# An additive coordinate preserving both signed and ordinary products
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise

namespace Directions.BandGap.Lift.Drop.Gram.Window

open Arithmetic Arithmetic.Stair Phase Corona Literal

variable {n m t d s r q : ℕ} {P : Finset ℂ} {K : IntermediateField ℚ ℝ}

variable {F T : PlaneMap} {w x y z g a : ℂ} {u : ℝ}

variable {Q R : Finset ℂ} {c b : ℂ} {k j l : ℕ}

variable {X Y E : Finset ℂ} {i h : ℕ}

variable {A B : Finset ℂ}

open Turn.Shapes Three

variable {α β γ δ : ℝ} {M L H J : Finset ℂ}
variable {S T₀ : Finset ℝ} {f : ℝ → ℂ} {d₀ : Bool}
local notation "φ" => Corona.phase



namespace Compression

open Real (pi)
variable {ψ : ℂ → ℝ}

def osc (α : ℝ) := Complex.exp (α*Complex.I)

theorem osc_ne (α : ℝ) : osc α≠0 := Complex.exp_ne_zero _

theorem osc_zero : osc 0=1 := by simp [osc]

theorem osc_sub (α β : ℝ) : osc (α-β)=osc α/osc β := by
  rw [osc,Complex.ofReal_sub,sub_mul,Complex.exp_sub,osc,osc]

theorem osc_add (α β : ℝ) : osc (α+β)=osc α*osc β := by
  rw [osc,Complex.ofReal_add,add_mul,Complex.exp_add,osc,osc]

theorem osc_mul (i : ℕ) (α : ℝ) : osc (i*α)=osc α^i := by
  rw [osc,Complex.ofReal_mul,Complex.ofReal_natCast,mul_assoc,Complex.exp_natCast_mul,osc]

theorem osc_arg (ha : |α|<pi) : (osc α).arg=α := by
  rw [osc,Complex.arg_exp_mul_I,toIocMod_eq_self,Set.mem_Ioc]
  rw [abs_lt] at ha
  exact ⟨ha.1,by linarith [ha.2]⟩

theorem osc_inj (ha : |α|<pi) (hb : |β|<pi) (he : osc α=osc β) : α=β :=
  (osc_arg ha).symm.trans ((congrArg Complex.arg he).trans (osc_arg hb))

theorem osc_period (ha : |α|<2*pi) (he : osc α=1) : α=0 := by
  have h : |α/2|<pi := by rw [abs_div,abs_of_pos (show (0:ℝ)<2 by norm_num)];linarith
  have e : osc (α/2)=osc (-(α/2)) := by
    rwa [←div_eq_one_iff_eq (osc_ne _),←osc_sub,show α/2 - -(α/2)=α by ring]
  linarith [osc_inj h (by rwa [abs_neg]) e]

structure Short (P : Finset ℂ) (ψ : ℂ → ℝ) (j : ℕ) : Prop where
  unit : UnitSet P
  pure : ∀ x∈P, ∀ y∈P, φ x=φ y
  spread : ∃ x∈P, ∃ y∈P, ψ x≠ψ y
  short : ∀ x∈P, |ψ x|<pi/2
  ratio : ∀ x∈P, ∀ y∈P, osc (ψ x-ψ y)=(x/y)^j
  positive : ∀ x∈P, ∀ y∈P, 0<((x/y)^j).re

theorem short_exists (hu : UnitSet P) (hn : P.Nonempty) (hp : ∀ x∈P, ∀ y∈P, φ x=φ y)
    (ho : ¬InOrbit P j) (hc : ∀ x∈P, ∀ y∈P, 0<((x/y)^j).re) :
    ∃ ψ : ℂ → ℝ, Short P ψ j := by
  obtain ⟨a,ha⟩ := hn
  let ψ : ℂ → ℝ := fun x => ((x/a)^j).arg
  have hψ (x : ℂ) (hx : x∈P) : osc (ψ x)=(x/a)^j := by
    have hn : ‖(x/a)^j‖=1 := by simp [hu _ hx,hu _ ha]
    simpa only [osc,ψ,hn,Complex.ofReal_one,one_mul] using Complex.norm_mul_exp_arg_mul_I ((x/a)^j)
  refine ⟨ψ,hu,hp,?_,fun _ hx => Complex.abs_arg_lt_pi_div_two_iff.mpr (.inl (hc _ hx _ ha)),?_,hc⟩
  · by_contra! he
    apply ho
    intro x hx y hy
    have h := (hψ _ hx).symm.trans ((congrArg osc (he x hx y hy)).trans (hψ _ hy))
    rw [div_pow,div_pow] at h
    have ha' := pow_ne_zero j (unit_ne (hu a ha))
    exact mul_right_cancel₀ ha' ((div_eq_div_iff ha' ha').mp h)
  intro x hx y hy
  rw [osc_sub,hψ x hx,hψ y hy,←div_pow,div_div_div_cancel_right₀ (unit_ne (hu _ ha))]

theorem Short.diff (o : Short P ψ j) (hx : x∈P) (hy : y∈P) : |ψ x-ψ y|<pi := by
  rw [abs_lt]
  constructor <;> linarith [(abs_lt.mp (o.short _ hx)).1,(abs_lt.mp (o.short _ hx)).2,
    (abs_lt.mp (o.short _ hy)).1,(abs_lt.mp (o.short _ hy)).2]

theorem Short.signed (o : Short P ψ j) (hx : x∈P) (hy : y∈P) (hz : z∈P) (hw : w∈P)
    (he : x*y=z*w ∨ x*y= -(z*w)) : ψ x+ψ y=ψ z+ψ w := by
  have h : (x/z)^j=(w/y)^j := by
    have hy' := unit_ne (o.unit _ hy)
    have hz' := unit_ne (o.unit _ hz)
    rcases he with h|h
    · rw [(div_eq_div_iff hz' hy').mpr (by rw [h,mul_comm])]
    have hq : x/z= -(w/y) := by rw [←neg_div,div_eq_div_iff hz' hy',neg_mul,h,mul_comm]
    rw [hq,neg_eq_neg_one_mul,mul_pow]
    rcases neg_one_pow_eq_or ℂ j with e|e
    · rw [e,one_mul]
    have hh := o.positive _ hx _ hz
    rw [hq,neg_eq_neg_one_mul,mul_pow,e,neg_one_mul,Complex.neg_re] at hh
    linarith [o.positive _ hw _ hy]
  have hh := osc_inj (o.diff hx hz) (o.diff hw hy) (by rw [o.ratio _ hx _ hz,o.ratio _ hw _ hy,h])
  linarith

end Compression

end Directions.BandGap.Lift.Drop.Gram.Window
