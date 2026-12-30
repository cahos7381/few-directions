module

public import Addenda.Results.JamisonLimit

/-!
# Affine changes of coordinates preserve directions and edge ratios
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Scale

open scoped Classical
open Gauge Parcel Atlas
variable {ι : Type} {S A B : Finset ι} {x y z u v : ι → ℂ} {i j k l o r₁ r₂ : ι}
  {a b c d t : ℂ} {D E : Finset ℂ} {n m r : ℕ}

open Filter
open scoped Topology
variable {α : Type} {F : Filter α} {w : α → ι → ℂ} {g : α → ι → ℂ}

variable {a₁ a₂ b₁ b₂ c₁ c₂ : ℂ}

def linear (x y : ι → ℂ) (a b c : ℂ) (i : ι) := a*x i + b*y i + c

def data (x y u v : ι → ℂ) :=
  ∃ a b c d p q : ℂ, a*d-b*c≠0 ∧ u = linear x y a b p ∧ v = linear x y c d q

def ratio (x y : ι → ℂ) (i j k l : ι) (t : ℂ) :=
  x i-x j=t*(x k-x l) ∧ y i-y j=t*(y k-y l)

theorem linear_ratio (h : ratio x y i j k l t) (a b c : ℂ) :
    linear x y a b c i-linear x y a b c j=t*(linear x y a b c k-linear x y a b c l) := by
  unfold linear
  linear_combination a*h.1 + b*h.2

theorem data.ratio (h : data x y u v) (ht : Scale.ratio x y i j k l t) :
    Scale.ratio u v i j k l t := by
  obtain ⟨a,b,c,d,p,q,_,rfl,rfl⟩ := h
  exact ⟨linear_ratio ht a b p,linear_ratio ht c d q⟩

theorem linear_bracket (x y : ι → ℂ) (a b c d p q : ℂ) (i j k l : ι) :
    bracket (linear x y a b p) (linear x y c d q) i j k l = (a*d-b*c)*bracket x y i j k l := by
  unfold bracket linear
  ring

theorem data.preserves (h : data x y u v) (S : Finset ι) : preserves S x y u v := by
  obtain ⟨a,b,c,d,p,q,_,rfl,rfl⟩ := h
  intro i _ j _ k _ l _ _ _ he
  rw [linear_bracket,he,mul_zero]

theorem data.proper (h : data x y u v) (hp : Proper S x y) : Proper S u v := by
  obtain ⟨a,b,c,d,p,q,hn,rfl,rfl⟩ := h
  constructor
  · intro i hi j hj he he'
    unfold linear at he he'
    apply hp.sep i hi j hj
    · apply mul_left_cancel₀ hn
      linear_combination d*he-b*he'
    apply mul_left_cancel₀ hn
    linear_combination a*he'-c*he
  intro i hi j hj k hk hij hik hjk
  change bracket _ _ j i k i ≠ 0
  rw [linear_bracket]
  exact mul_ne_zero hn (hp.gen _ hi _ hj _ hk hij hik hjk)

theorem data.budget (h : data x y u v) (hp : Proper S x y) :
    (rays S u v).card ≤ (rays S x y).card :=
  (h.preserves S).card (h.proper hp).sep

end Scale

end Directions
