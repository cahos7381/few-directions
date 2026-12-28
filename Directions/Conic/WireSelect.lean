module

public import Directions.Conic.WireLitCover

/-!
# Selecting many disjoint edges on a single branch of each conic
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Wiring

open scoped Classical
open Grid Corners Views Views.Spread Observers
variable {P A B V X Y : Finset ℂ} {S : Finset ℝ} {x y z t p q a b c d : ℂ}
    {n m k r i j l u v w g b₀ s e N M K : ℕ}

open Sweep Sweep.Equation
variable {U : Finset (Finset ℂ)} {f : Branch} {b₁ : Bool}
  {e₁ e₂ e₃ : ℂ × ℂ} {R T L : ℕ}

def sticks (P X : Finset ℂ) (b : Bool) := (X ×ˢ X).filter fun e =>
  e.1.re<e.2.re ∧ (∃ t, Mark P X e.1 e.2 t ∨ Mark P X e.2 e.1 t) ∧
    EmptyArc P (rail (formula P X) b) e.1 e.2

def vote (P X : Finset ℂ) : Bool :=
  decide ((sticks P X false).card≤(sticks P X true).card)

def chosen (P X : Finset ℂ) := sticks P X (vote P X)
def branch (P X : Finset ℂ) := rail (formula P X) (vote P X)

theorem vote_max (P X : Finset ℂ) (b : Bool) : (sticks P X b).card≤(chosen P X).card := by
  unfold chosen vote
  by_cases h : (sticks P X false).card≤(sticks P X true).card
  · cases b <;> simp [h]
  cases b <;> simp [h];omega

theorem chosen_lower (hP : Regular P) (hx : Full P X) :
    (lamps P X).card≤4*(chosen P X).card := by
  let F (b : Bool) := (sticks P X b).image Prod.fst ∪ (sticks P X b).image Prod.snd
  have hs : lamps P X ⊆ univ.biUnion F := by
    intro x hx'
    obtain ⟨hx',y,hy,h⟩ := mem_filter.mp hx'
    obtain ⟨b,he⟩ := h.2
    apply mem_biUnion.mpr
    refine ⟨b,mem_univ _,?_⟩
    rcases lt_or_gt_of_ne (hP.re_ne (hx.sub hx') (hx.sub hy) h.sep) with hl|hl
    · exact mem_union_left _ (mem_image.mpr
        ⟨(x,y),mem_filter.mpr ⟨mem_product.mpr ⟨hx',hy⟩,hl,h.1,he⟩,rfl⟩)
    exact mem_union_right _ (mem_image.mpr
      ⟨(y,x),mem_filter.mpr ⟨mem_product.mpr ⟨hy,hx'⟩,hl,h.symm.1,he.symm⟩,rfl⟩)
  have he (b) (_ : b∈(univ : Finset Bool)) : (F b).card≤2*(chosen P X).card := by
    rw [two_mul]
    exact le_trans (card_union_le ..) (Nat.add_le_add (card_image_le.trans (vote_max P X b))
      (card_image_le.trans (vote_max P X b)))
  apply ((card_le_card hs).trans card_biUnion_le).trans
  apply (sum_le_sum he).trans_eq
  simp [←mul_assoc]

theorem mark_bound (hP : Regular P) (U : Finset (Finset ℂ)) (x y : ℂ) :
    (U.filter fun X => ∃ t, Mark P X x y t).card≤6 := by
  let F (t : Paint) := U.filter fun X => Mark P X x y t
  have hf (t) (_ : t∈(univ : Finset Paint)) : (F t).card≤1 :=
    card_le_one.mpr fun _ h _ h' => Mark.unique hP (mem_filter.mp h).2 (mem_filter.mp h').2
  have hs : (U.filter fun X => ∃ t, Mark P X x y t)⊆univ.biUnion F := by
    intro X hx
    obtain ⟨hx,t,ht⟩ := mem_filter.mp hx
    exact mem_biUnion.mpr ⟨t,mem_univ _,mem_filter.mpr ⟨hx,ht⟩⟩
  apply ((card_le_card hs).trans card_biUnion_le).trans
  apply (sum_le_sum hf).trans_eq
  rw [sum_const,smul_eq_mul,mul_one,card_univ]
  decide

theorem chosen_repeats (hP : Regular P) (U : Finset (Finset ℂ)) (e : ℂ × ℂ) :
    (U.filter fun X => e∈chosen P X).card≤12 := by
  apply le_trans _ (Nat.add_le_add (mark_bound hP U e.1 e.2) (mark_bound hP U e.2 e.1))
  apply le_trans _ (card_union_le ..)
  apply card_le_card
  intro X hx
  obtain ⟨hx,he⟩ := mem_filter.mp hx
  obtain ⟨t,ht|ht⟩ := (mem_filter.mp he).2.2.1
  · exact mem_union_left _ (mem_filter.mpr ⟨hx,t,ht⟩)
  exact mem_union_right _ (mem_filter.mpr ⟨hx,t,ht⟩)

end Wiring

end Directions
