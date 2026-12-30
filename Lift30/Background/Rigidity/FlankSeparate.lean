module

public import Lift30.Background.Rigidity.FlankRealize

/-!
# What is forced by the full number of labels before reduction modulo N
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Flank

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Shapes Turn.Petals Turn.Critical Turn.Run Turn.Rim Turn.Neck
variable {P Q S V R : Finset ℂ} {F L : PlaneMap} {A B C D : Finset ℕ}
  {g α β x y : ℂ} {a b c d e f i j k l h n m N r t p q u v w : ℕ}
variable {M : ℕ}
def Base (t b c : ℕ) := Icc 1 (2*t-3) ∪ band b t ∪ band c t

theorem base_mem : i∈Base t b c ↔ (1 ≤ i ∧ i≤2*t-3) ∨
    (b≤ i ∧ i≤b+t-1) ∨ (c≤ i ∧ i≤c+t-1) := by
  simp only [Base,band,mem_union,mem_Icc,or_assoc]

theorem base_eq (ht : 3≤t) (hb : t≤b) (hc : b<c) :
    sums (shape t b c)=insert (b+c) (Base t b c) := all_rows (by omega) hb hc

theorem base_card (ht : 3≤t) (hb : t≤b) (hc : b<c) :
    (Base t b c).card=4*t-3 ↔ 2*t-2≤b ∧ b+t≤c := by
  let A := Icc 1 (2*t-3)
  let B := band b t
  let C := band c t
  have ha : A.card=2*t-3 := by rw [show A=Icc 1 (2*t-3) from rfl,Nat.card_Icc];omega
  have hb' : B.card=t := by unfold B band;rw [Nat.card_Icc];omega
  have hc' : C.card=t := by unfold C band;rw [Nat.card_Icc];omega
  change (A∪B∪C).card=_ ↔ _
  constructor
  · intro h
    have h₁ := card_union_le A B
    have h₂ := card_union_le (A∪B) C
    have h₃ : Disjoint A B := card_union_eq_card_add_card.mp (by omega)
    have h₄ : Disjoint (A∪B) C := card_union_eq_card_add_card.mp (by omega)
    constructor
    · by_contra! hx
      exact disjoint_left.mp h₃ (show b∈A from mem_Icc.mpr (by omega)) (mem_Icc.mpr (by omega))
    by_contra! hx
    exact disjoint_left.mp h₄ (mem_union_right _ (show c∈B from mem_Icc.mpr (by omega)))
      (mem_Icc.mpr (by omega))
  rintro ⟨hu,hv⟩
  have h₃ : Disjoint A B := by
    refine disjoint_left.mpr ?_
    intro x hx hy
    have := mem_Icc.mp hx
    have := mem_Icc.mp hy
    omega
  have h₄ : Disjoint (A∪B) C := by
    refine disjoint_left.mpr ?_
    intro x hx hy
    have := mem_Icc.mp hy
    rcases mem_union.mp hx with hx|hx <;> have := mem_Icc.mp hx <;> omega
  rw [card_union_of_disjoint h₄,card_union_of_disjoint h₃]
  omega

theorem base_out (ht : 3≤t) (hb : t≤b) (hc : b<c) : b+c∉Base t b c := by
  rw [base_mem]
  omega

theorem base_le (ht : 3≤t) (_hb : t≤b) (hc : b<c) : (Base t b c).card≤4*t-3 := by
  refine (card_union_le _ _).trans ((Nat.add_le_add_right (card_union_le _ _) _).trans ?_)
  simp only [band,Nat.card_Icc]
  omega

def vertices (g : ℂ) (t b c : ℕ) := (shape t b c).image (g^·)

theorem top_iff (ht : 3≤t) (hb : t≤b) (hc : b<c) (hN : c<N)
    (hg : IsPrimitiveRoot g N) :
    (lines (vertices g t b c)).card=4*t-2 ↔
      2*t-2≤b ∧ b+t≤c ∧
      Set.InjOn (g^·) (↑(insert (b+c) (Base t b c)) : Set ℕ) := by
  obtain ⟨-,-,he⟩ := bounded (by omega) hg (inside hc hN hb)
  rw [vertices,he,base_eq ht hb hc]
  have ha := card_insert_of_notMem (base_out ht hb hc)
  have hv := base_le ht hb hc
  have hq := card_image_le (f:=(g^·)) (s:=insert (b+c) (Base t b c))
  rw [←card_image_iff,←and_assoc,←base_card ht hb hc]
  omega

end Turn.Flank

end Directions
