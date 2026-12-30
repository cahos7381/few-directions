/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Fields.ArithmeticWindowCentre

/-!
# Four consecutive restricted sums from a dense sign class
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


open Hyper

theorem central {X : Finset ℕ} (hx : ∀ x∈X,x≤r) (hs : r+2<2*X.card) :
    ∃ x∈X, ∃ y∈X, x≠y ∧ x+y=r := by
  let Y := X.image (fun i => r-i)
  have hc : Y.card=X.card := card_image_of_injOn (by
    intro i hi j hj he
    change r-i=r-j at he
    have := hx _ hi
    have := hx _ hj
    omega)
  have hu : (X∪Y).card ≤ r+1 := by
    rw [←card_range (r+1)]
    apply card_le_card
    intro i hi
    rcases mem_union.mp hi with hi|hi
    · exact mem_range.mpr (Nat.lt_succ_of_le (hx _ hi))
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (by omega)
  by_contra! h
  have ht : ∀ x∈X∩Y, 2*x=r := by
    intro x hx'
    obtain ⟨h₁,h₂⟩ := mem_inter.mp hx'
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h₂
    have := hx _ hy
    have := h _ h₁ _ hy
    omega
  have hl : (X∩Y).card≤1 := card_le_one_iff.mpr fun ha hb => by
    have := ht _ ha
    have := ht _ hb
    omega
  have := card_union_add_card_inter X Y
  omega

def occupied (P : Finset ℂ) (α β : ℝ) (k : ℕ) :=
  (range (k+1)).filter (fun i => point α β i∈P)

namespace PairRun
variable (o : PairRun P α β h k)
include o

theorem cover : P.card≤(occupied P α β k).card + (h-1)*(occupied P (-α) β k).card := by
  let U := (occupied P α β k).image (point α β)
  let V := (occupied P (-α) β k).image (point (-α) β)
  have hu : U.card≤(occupied P α β k).card := card_image_le
  have hv : V.card≤(occupied P (-α) β k).card := card_image_le
  have hh : P ⊆ U ∪ if h=2 then V else ∅ := by
    intro z hz
    obtain ⟨i,hi,rfl|⟨e,rfl⟩⟩ := o.mem _ hz
    · exact mem_union_left _ (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr (by omega),hz⟩,rfl⟩)
    have eq : -point α β i=point (-α) β i := by apply Complex.ext <;> simp [point]
    rw [ite_eq_left e,eq]
    exact mem_union_right _ (mem_image.mpr ⟨i,mem_filter.mpr
      ⟨mem_range.mpr (by omega),eq ▸ hz⟩,rfl⟩)
  have hl := (card_le_card hh).trans (card_union_le _ _)
  rcases o.signs with rfl|rfl
  · simp only [show ¬((1:ℕ)=2) by decide,↓reduceIte,card_empty] at hl
    omega
  simp only [↓reduceIte] at hl
  omega

theorem dense (hm : 2*(codes P).card+20≤5*P.card) :
    ∃ γ : ℝ, γ≠0 ∧ 2*k+8≤3*(occupied P γ β k).card := by
  have hl := o.cover
  have hs := o.size
  rcases o.signs with e|e
  · rw [e,Nat.sub_self,zero_mul] at hl
    rw [e,mul_one] at hs
    exact ⟨α,o.scale,by omega⟩
  rw [e,show 2-1=1 by decide,one_mul] at hl
  rw [e] at hs
  by_cases h' : 2*k+8≤3*(occupied P α β k).card
  · exact ⟨_,o.scale,h'⟩
  exact ⟨-α,neg_ne_zero.mpr o.scale,by omega⟩

end PairRun

end Directions.BandGap.Lift.Drop.Gram.Window
