module

public import Lift30.Background.Groups.BoundedCoverDivides

/-!
# Counting ordered triples by cyclic permutation modulo three
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Pressure.Cover

open scoped Classical Pointwise
open Energy Incidence CompleteViews.Rates
variable {G : Type*} [CommGroup G] [DecidableEq G] {A B : Finset G} {x y z : G}
  {k a b n m N u v w h t : ℕ}
variable {c d p q : G} {l i j : ℕ}
variable {H X Y U V : Finset G}
def triples (A : Finset G) (z : G) :=
  (A ×ˢ A ×ˢ A).filter fun p => p.1*(p.2.1*p.2.2)=z

theorem triple_mem {a b c : G} :
    (a,b,c)∈triples A z ↔ a∈A ∧ b∈A ∧ c∈A ∧ a*(b*c)=z := by
  simp only [triples,mem_filter,mem_product]
  tauto

def roll (A : Finset G) (z : G) (p : ↥(triples A z)) : ↥(triples A z) :=
  ⟨(p.val.2.1,p.val.2.2,p.val.1),by
    rcases p with ⟨⟨a,b,c⟩,hp⟩
    obtain ⟨ha,hb,hc,he⟩ := triple_mem.mp hp
    exact triple_mem.mpr ⟨hb,hc,ha,by rwa [←mul_assoc,mul_comm (b*c)]⟩⟩

theorem fixed (A : Finset G) (z : G) :
    Fintype.card (Function.fixedPoints (roll A z))=countAt A z := by
  let W := A.filter fun x => x^3=z
  let f : ↥W → Function.fixedPoints (roll A z) := fun x =>
    ⟨⟨(x.val,x.val,x.val),triple_mem.mpr
      ⟨(mem_filter.mp x.property).1,(mem_filter.mp x.property).1,(mem_filter.mp x.property).1,
        by rw [←sq,←pow_succ'];exact (mem_filter.mp x.property).2⟩⟩,rfl⟩
  have hi : Function.Injective f := by
    intro x y he
    exact Subtype.ext (congrArg (fun p => p.val.val.1) he)
  have hs : Function.Surjective f := by
    rintro ⟨⟨⟨a,b,c⟩,hp⟩,h⟩
    have he : (b,c,a)=(a,b,c) := congrArg Subtype.val h
    obtain ⟨rfl,hb⟩ := Prod.mk.inj he
    obtain ⟨rfl,-⟩ := Prod.mk.inj hb
    obtain ⟨ha,-,-,he⟩ := triple_mem.mp hp
    exact ⟨⟨_,mem_filter.mpr ⟨ha,by rw [pow_succ',sq];exact he⟩⟩,rfl⟩
  rw [←Fintype.card_congr (Equiv.ofBijective f ⟨hi,hs⟩),Fintype.card_coe]
  rfl

theorem triple_mod (A : Finset G) (z : G) :
    (triples A z).card ≡ countAt A z [MOD 3] := by
  have hr : (roll A z)^[3^1]=id := by funext p;rfl
  have := Equiv.Perm.card_fixedPoints_modEq (p:=3) (n:=1) hr
  rwa [Fintype.card_coe,fixed] at this

end Pressure.Cover

end Directions
