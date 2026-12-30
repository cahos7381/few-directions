module

public import Lift30.Background.Rigidity.SharpCoverFourth

/-!
# Cyclic permutation of five positions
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
def quints (A : Finset G) (z : G) :=
  (A ×ˢ A ×ˢ A ×ˢ A ×ˢ A).filter fun p =>
    p.1*(p.2.1*(p.2.2.1*(p.2.2.2.1*p.2.2.2.2)))=z

def fifths (A : Finset G) (z : G) := (A.filter fun x => x^5=z).card

theorem quint_mem {a b c d e : G} :
    (a,b,c,d,e)∈quints A z ↔ a∈A ∧ b∈A ∧ c∈A ∧ d∈A ∧ e∈A ∧ a*(b*(c*(d*e)))=z := by
  simp only [quints,mem_filter,mem_product]
  tauto

def roll5 (A : Finset G) (z : G) (p : ↥(quints A z)) : ↥(quints A z) :=
  ⟨(p.val.2.1,p.val.2.2.1,p.val.2.2.2.1,p.val.2.2.2.2,p.val.1),by
    rcases p with ⟨⟨a,b,c,d,e⟩,hp⟩
    obtain ⟨ha,hb,hc,hd,he,hz⟩ := quint_mem.mp hp
    exact quint_mem.mpr ⟨hb,hc,hd,he,ha,by
      change b*(c*(d*(e*a)))=z
      rw [←hz,←mul_assoc d,←mul_assoc c,←mul_assoc b,mul_comm _ a]⟩⟩

theorem fixed5 (A : Finset G) (z : G) :
    Fintype.card (Function.fixedPoints (roll5 A z))=fifths A z := by
  let W := A.filter fun x => x^5=z
  let f : ↥W → Function.fixedPoints (roll5 A z) := fun x =>
    ⟨⟨(x.val,x.val,x.val,x.val,x.val),by
      obtain ⟨hx,he⟩ := mem_filter.mp x.property
      exact quint_mem.mpr ⟨hx,hx,hx,hx,hx,by simp only [pow_succ',pow_zero,mul_one] at he ⊢;exact he⟩⟩,rfl⟩
  have hi : Function.Injective f := by
    intro x y he
    exact Subtype.ext (congrArg (fun p => p.val.val.1) he)
  have hs : Function.Surjective f := by
    rintro ⟨⟨⟨a,b,c,d,e⟩,hp⟩,h⟩
    have he : (b,c,d,e,a)=(a,b,c,d,e) := congrArg Subtype.val h
    obtain ⟨rfl,hb⟩ := Prod.mk.inj he
    obtain ⟨rfl,hc⟩ := Prod.mk.inj hb
    obtain ⟨rfl,hd⟩ := Prod.mk.inj hc
    obtain ⟨rfl,-⟩ := Prod.mk.inj hd
    obtain ⟨ha,-,-,-,-,he⟩ := quint_mem.mp hp
    exact ⟨⟨_,mem_filter.mpr ⟨ha,by simp only [pow_succ',pow_zero,mul_one] at he ⊢;exact he⟩⟩,rfl⟩
  rw [←Fintype.card_congr (Equiv.ofBijective f ⟨hi,hs⟩),Fintype.card_coe]
  rfl

theorem quint_mod (A : Finset G) (z : G) :
    (quints A z).card ≡ fifths A z [MOD 5] := by
  have hr : (roll5 A z)^[5^1]=id := by funext p;rfl
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have := Equiv.Perm.card_fixedPoints_modEq (p:=5) (n:=1) hr
  rw [Fintype.card_coe] at this
  rw [←fixed5]
  convert this using 1
  congr 1
  exact Subsingleton.elim ..

theorem Hollow.fifths_sum (f : Hollow A) :
    (∑ z∈restricted A, fifths A z)=A.card := by
  rw [card_eq_sum_card_fiberwise (s:=A) (t:=restricted A) (f:=fun x => x^5)
    (by
      intro x hx
      have h := f.sub hx
      simp only [pow_succ',pow_zero,mul_one]
      exact f.group.mul_mem h (f.group.mul_mem h (f.group.mul_mem h (f.group.mul_mem h h))))]
  rfl

end Pressure.Cover

end Directions
