/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Fields.ArithmeticTwistPool

/-!
# Proper packets of finite or infinite order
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



structure ProperFrame (a g : ℂ) (h k : ℕ) : Prop where
  anchor : ‖a‖=1
  step : ‖g‖=1
  pos : 0<h
  width : 0<k
  proper : ∀ i≤2*k, ∀ l≤2*k, (g^i)^h=(g^l)^h → i=l

structure Packet (P : Finset ℂ) (a g : ℂ) (h k : ℕ) : Prop where
  frame : ProperFrame a g h k
  sub : P⊆stack a g h (k+1)
  first : a∈P
  last : ∃ x∈P, x∈Directions.layer h (a*g^k)
  stride : g∈pool P
  roots : Directions.roots h ⊆ pool P
  size : k*h+P.card≤(codes P).card+2

theorem proper_of_free (hf : Corona.Frame a g h (k+1)) : ProperFrame a g h k := by
  refine ⟨hf.anchor,hf.step,hf.pos,by have := hf.width;omega,?_⟩
  intro i _ l _ e
  have hn (i : ℕ) : ‖g^i‖=1 := by rw [norm_pow,hf.step,one_pow]
  have h := (phase_eq (hn i) (hn l)).mpr ⟨_,hf.pos,e⟩
  rw [phase_pow hf.step,phase_pow hf.step] at h
  exact hf.coord_inj (congrArg (φ a+·) h)

theorem Packed.packet (o : Packed P a g h k) : Packet P a g h k :=
  ⟨proper_of_free o.frame,o.sub,o.first,o.last,o.stride,o.roots,by rw [←prod_card];exact o.size⟩

theorem Packet.compatible (o : Packet P a g h k) (hu : UnitSet P) (hp : Over K P)
    (hn : 5≤P.card) : Compatible K h g := by
  obtain ⟨u,hs⟩ := (real_parts hu hp hn).system hu (by omega)
  exact ⟨u,hs.nonzero,hs.square,pool_axes hs o.stride,fun _ hx => pool_axes hs (o.roots hx)⟩

namespace Compression
open Real (pi)
variable {ψ : ℂ → ℝ}

theorem separated_arc (hu : ‖g‖=1) (hh : 0<h)
    (hr : ∀ z∈Directions.roots h, z^j=1) (he : osc δ=g^j)
    (hd : δ≠0) (hk : |(k:ℝ)*δ|<pi) (hi : i≤2*k) (hl : l≤2*k)
    (hp : (g^i)^h=(g^l)^h) : i=l := by
  have hq : g^i/g^l∈Directions.roots h := by
    rw [mem_roots hh,div_pow,hp,div_self (pow_ne_zero _ (pow_ne_zero _ (unit_ne hu)))]
  have hx : |(i:ℝ)-l|≤2*k := by
    have hi' : (i:ℝ)≤2*k := by exact_mod_cast hi
    have hl' : (l:ℝ)≤2*k := by exact_mod_cast hl
    rw [abs_sub_le_iff]
    constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) i,Nat.cast_nonneg (α:=ℝ) l]
  have hy : |((i:ℝ)-l)*δ|<2*pi := by
    rw [abs_mul]
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)] at hk
    exact (mul_le_mul_of_nonneg_right hx (abs_nonneg _)).trans_lt (by linarith)
  have ho : osc (((i:ℝ)-l)*δ)=1 := by
    rw [sub_mul,osc_sub,osc_mul,osc_mul,he,pow_right_comm g j i,pow_right_comm g j l,
      ←div_pow,hr _ hq]
  exact_mod_cast sub_eq_zero.mp ((mul_eq_zero.mp (osc_period hy ho)).resolve_right hd)

end Compression

end Directions.BandGap.Lift.Drop.Gram.Window
