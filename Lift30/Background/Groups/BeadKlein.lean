module

public import Lift30.Background.Groups.BeadDouble

/-!
# The Klein four action on all inverse selections
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Neck

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Shapes Turn.Petals Turn.Critical Turn.Run Turn.Rim
variable {P Q S V R A B C U W T : Finset ℂ} {F L : PlaneMap}
  {x y z v w u a b c g p q α β δ : ℂ} {i j k l h n m N r t d : ℕ}
def allSlices (r : ℕ) := (sides r).powerset.filter fun V => Slice V r

theorem slices_mem : U∈allSlices r ↔ Slice U r := by
  rw [allSlices,mem_filter,mem_powerset]
  exact and_iff_right_of_imp fun h => h.sub

theorem slice_neg (s : Slice U r) : Slice (-U) r := by
  refine ⟨s.width,?_,?_,by rw [card_neg,s.size]⟩
  · intro x hx
    obtain ⟨h₁,h₂⟩ := sides_mem.mp (s.sub (mem_neg'.mp hx))
    rw [neg_sq] at h₂
    have hp := Nat.mul_pos (show 0<2 by decide) s.width
    rw [mem_roots hp,(even_two_mul r).neg_pow] at h₁
    exact sides_mem.mpr ⟨(mem_roots hp).mpr h₁,h₂⟩
  intro x hx hy
  exact s.avoid _ (mem_neg'.mp hx) (by rw [inv_neg];exact mem_neg'.mp hy)

theorem slice_inv (s : Slice U r) : Slice U⁻¹ r := by
  refine ⟨s.width,?_,?_,by rw [card_inv,s.size]⟩
  · intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_inv.mp hx
    exact inverse_side s.width (s.sub hz)
  intro x hx hy
  exact s.avoid _ (mem_inv'.mp hx) (mem_inv'.mp hy)

def act (i : Bool × Bool) (U : Finset ℂ) :=
  let W := if i.2 then U⁻¹ else U
  if i.1 then -W else W

theorem act_mem (i : Bool × Bool) (hu : U∈allSlices r) : act i U∈allSlices r := by
  rw [slices_mem] at hu ⊢
  rcases i with ⟨a,b⟩
  cases a <;> cases b
  · exact hu
  · exact slice_inv hu
  · exact slice_neg hu
  · exact slice_neg (slice_inv hu)

theorem act_iff : Same U V ↔ ∃ i∈(univ : Finset (Bool × Bool)), act i U=V := by
  constructor
  · rintro (h|h|h|h)
    · exact ⟨(false,false),mem_univ _,h⟩
    · exact ⟨(true,false),mem_univ _,h⟩
    · exact ⟨(false,true),mem_univ _,h⟩
    exact ⟨(true,true),mem_univ _,h⟩
  rintro ⟨⟨a,b⟩,-,rfl⟩
  cases a <;> cases b <;> simp [Same,act]

def plus (i j : Bool × Bool) := (xor i.1 j.1,xor i.2 j.2)

theorem plus_twice (i j) : plus (plus i j) j=i := by
  simp [plus]

theorem act_comp (i j U) : act i (act j U)=act (plus i j) U := by
  rcases i with ⟨a,b⟩
  rcases j with ⟨c,e⟩
  cases a <;> cases b <;> cases c <;> cases e <;> simp [plus,act,flip_neg]

theorem transport (i U) :
    (univ.filter (fun j => act j (act i U)=act i U)).card=
    (univ.filter (fun j => act j U=act i U)).card := by
  refine card_bij' (fun j _ => plus j i) (fun j _ => plus j i) ?_ ?_
    (fun j _ => plus_twice ..) (fun j _ => plus_twice ..)
  · exact fun j hj => mem_filter.mpr ⟨mem_univ _,by rw [←act_comp];exact (mem_filter.mp hj).2⟩
  exact fun j hj => mem_filter.mpr ⟨mem_univ _,by rw [act_comp,plus_twice];exact (mem_filter.mp hj).2⟩

end Turn.Neck

end Directions
