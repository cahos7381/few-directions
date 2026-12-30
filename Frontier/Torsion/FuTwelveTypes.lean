/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Torsion.FuTwelveSplit

/-!
# The three candidate shapes for two altered triangles
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

namespace Fu
open _root_.Directions.Torsion
open scoped ComplexConjugate
namespace Panel
open Six

variable {m : ℕ} {x y z e f ω : ℂ} {U : Finset ℂ}

def duo (e f : ℂ) : Multiset ℂ := e ::ₘ f ::ₘ 0
def quad (a b c d : ℂ) : Multiset ℂ := a ::ₘ b ::ₘ c ::ₘ d ::ₘ 0

def typeI (U : Finset ℂ) (V : Multiset ℂ) (ω x : ℂ) : Prop :=
  U.val=quad x (ω/x) (ω*x) (ω^2/x) ∧ V=duo x (ω/x)
def typeII (U : Finset ℂ) (V : Multiset ℂ) (ω x : ℂ) : Prop :=
  U.val=quad x (x^3) (ω/x^3) (ω^2/x^3) ∧ V=duo (ω/x) (ω^2/x)
def typeIII (U : Finset ℂ) (V : Multiset ℂ) (ω x : ℂ) : Prop :=
  U.val=quad (ω/x) (ω^2/x) (ω^2*x^3) (1/x^3) ∧ V=duo x (ω^2/x^3)

def Typed (m : ℕ) (U : Finset ℂ) (V : Multiset ℂ) : Prop :=
  ∃ ω x : ℂ, IsPrimitiveRoot ω 3 ∧ ω^m=1 ∧ x^m=1 ∧
    (typeI U V ω x ∨ typeII U V ω x ∨ typeIII U V ω x)

theorem duo_swap (e f : ℂ) : duo e f=duo f e := Multiset.cons_swap e f 0

theorem join_cons (x : ℂ) (M : Multiset ℂ) : x ::ₘ M = (x ::ₘ (0:Multiset ℂ))+M := by
  rw [Multiset.cons_add,zero_add]

theorem regroup (x : ℂ) (M : Multiset ℂ) : x ::ₘ M = ({x} : Multiset ℂ)+M :=
  join_cons x M

structure Matched (m : ℕ) (U : Finset ℂ) (e f ω x y : ℂ) : Prop where
  cube : IsPrimitiveRoot ω 3
  power : ω^m=1
  left : x^m=1
  right : y^m=1
  pos : 0<m
  distinct : e≠f
  nonzero : x*y≠1
  eq : bundle U e f=packet ω x+packet ω y
  prod : (e*f)^2*x*y=1

namespace Matched
variable (d : Matched m U e f ω x y)
include d
theorem nx : x≠0 := unit_ne (root_unit d.pos d.left)
theorem ny : y≠0 := unit_ne (root_unit d.pos d.right)
theorem nw : ω≠0 := cube_nonzero d.cube

theorem turn : Matched m U e f ω y x :=
  ⟨d.cube,d.power,d.right,d.left,d.pos,d.distinct,by rw [mul_comm];exact d.nonzero,
    d.eq.trans (add_comm ..),by rw [mul_right_comm];exact d.prod⟩

theorem swap : Matched m U f e ω x y :=
  ⟨d.cube,d.power,d.left,d.right,d.pos,d.distinct.symm,d.nonzero,
    by rw [show bundle U f e=bundle U e f from congrArg (U.val+·) (duo_swap f e)];exact d.eq,
    by rw [mul_comm f];exact d.prod⟩

theorem flip : Matched m U e f (ω^2) x y := by
  have ht (z : ℂ) : packet (ω^2) z=packet ω z := by
    have hh : (ω^2)^2=ω := by linear_combination ω*d.cube.pow_eq_one
    rw [packet,packet,hh,Multiset.cons_swap (ω^2/z) (ω/z)]
  exact ⟨d.cube.pow_of_coprime 2 (by decide),by rw [←pow_mul,mul_comm,pow_mul,d.power,one_pow],
    d.left,d.right,d.pos,d.distinct,d.nonzero,by rw [ht,ht];exact d.eq,d.prod⟩

theorem type_one (hy : y=ω/x) (he : duo e f=duo x y) : Typed m U (duo e f) := by
  have hx := d.nx
  have hw := d.nw
  have hu : ω/y=x := by rw [hy];field_simp
  have hv : ω^2/y=ω*x := by rw [hy];field_simp
  refine ⟨ω,x,d.cube,d.power,d.left,Or.inl ⟨?_,by rw [he,hy]⟩⟩
  apply add_right_cancel (b:=duo e f)
  rw [show U.val+duo e f=bundle U e f from rfl,d.eq,he,packet,packet,hu,hv,hy]
  simp only [quad,duo,regroup]
  ac_rfl

theorem type_two (hy : y=x^3) (he : duo e f=duo (ω/x) (ω^2/x)) :
    Typed m U (duo e f) := by
  refine ⟨ω,x,d.cube,d.power,d.left,Or.inr (Or.inl ⟨?_,he⟩)⟩
  apply add_right_cancel (b:=duo e f)
  rw [show U.val+duo e f=bundle U e f from rfl,d.eq,he,hy]
  simp only [quad,duo,packet,regroup]
  ac_rfl

theorem type_three (hy : y=ω^2*x^3) (he : duo e f=duo x (ω/y)) :
    Typed m U (duo e f) := by
  have hx := d.nx
  have hw := d.nw
  have hu : ω/y=ω^2/x^3 := by
    rw [hy]
    field_simp
    linear_combination -d.cube.pow_eq_one
  have hv : ω^2/y=1/x^3 := by rw [hy];field_simp
  refine ⟨ω,x,d.cube,d.power,d.left,Or.inr (Or.inr ⟨?_,he.trans (by rw [hu])⟩)⟩
  apply add_right_cancel (b:=duo e f)
  rw [show U.val+duo e f=bundle U e f from rfl,d.eq,he,packet,packet,hu,hv,hy]
  simp only [quad,duo,regroup]
  ac_rfl

end Matched
end Panel
end Fu

end Directions.BandGap.Lift
