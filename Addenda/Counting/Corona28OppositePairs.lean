module

public import Addenda.Counting.Corona28ReflectionSecond

/-!
# Binary assignments constrained by an involution with at most one fixed point
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate Pointwise Classical

namespace Directions.Corona

open Phase Turn Turn.Petals Turn.Shapes Turn.Rim Bands Bands.Critical

variable {P Q U V X Y C D T S A B : Finset ℂ} {h q k r n m e : ℕ} {a b c d g v z x y : ℂ}


namespace Opposite

/-- When p is true the two bits agree. Otherwise they are opposite. -/
structure Pairing (U : Finset ℂ) (f : ℂ → ℂ) (p : Prop) : Prop where
  maps : ∀ x∈U, f x∈U
  twice : ∀ x∈U, f (f x)=x
  unique : ∀ x∈U, ∀ y∈U, f x=x → f y=y → x=y
  consistent : ∀ x∈U, f x=x → p

def cell (f : ℂ → ℂ) (x : ℂ) : Finset ℂ := {x,f x}

def pick (U : Finset ℂ) := if h : U.Nonempty then Classical.choose h else 0

def tag (f : ℂ → ℂ) (p : Prop) (x : ℂ) : Prop := p ∨ pick (cell f x)=x

def matchesRule (U : Finset ℂ) (f : ℂ → ℂ) (p : Prop) (X : Finset ℂ) :=
  ∀ x∈U, f x∈X ↔ (x∈X ↔ p)

def table (U : Finset ℂ) (f : ℂ → ℂ) (p : Prop) :=
  U.powerset.filter (matchesRule U f p)

variable {f : ℂ → ℂ} {p : Prop} (s : Pairing U f p)
include s

theorem Pairing.same (hx : x∈U) : cell f (f x)=cell f x := by
  rw [cell,cell,s.twice _ hx,pair_comm]

theorem Pairing.equiv (hx : x∈U) : cell f x=cell f y ↔ x=y ∨ f x=y := by
  constructor
  · intro he
    have hy : y∈cell f x := he.symm.subset (mem_insert_self ..)
    exact ((mem_insert.mp hy).imp_right mem_singleton.mp).imp Eq.symm Eq.symm
  rintro (rfl|rfl)
  · rfl
  exact (s.same hx).symm

theorem Pairing.cell_count : (U.image (cell f)).card=(U.card+1)/2 := by
  let act := fun (b : Bool) (x : ℂ) => if b then f x else x
  have hm : ∀ i∈(univ : Finset Bool), ∀ x∈U, act i x∈U := by
    intro i _ x hx
    cases i
    · exact hx
    exact s.maps x hx
  have he : ∀ x∈U, ∀ y∈U, cell f x=cell f y ↔
      ∃ i∈(univ : Finset Bool), act i x=y := by
    intro x hx y _
    rw [s.equiv hx]
    constructor
    · rintro (h|h)
      · exact ⟨false,mem_univ _,h⟩
      exact ⟨true,mem_univ _,h⟩
    rintro ⟨i,-,h⟩
    cases i
    · exact .inl h
    exact .inr h
  have hb := Turn.Neck.orbits _ _ act (cell f) hm he (by
    intro x hx i _
    cases i
    · rfl
    rw [card_filter,card_filter,Fintype.sum_bool,Fintype.sum_bool]
    simp only [act,ite_true,Bool.false_eq_true,ite_false,s.twice x hx]
    omega)
  rw [Fintype.sum_bool,Finset.card_univ,Fintype.card_bool] at hb
  simp only [act,ite_true,Bool.false_eq_true,ite_false,filter_true] at hb
  have hc : (U.filter (fun x => f x=x)).card≤1 := by
    apply card_le_one_iff.mpr
    intro x y hx hy
    exact s.unique _ (mem_filter.mp hx).1 _ (mem_filter.mp hy).1
      (mem_filter.mp hx).2 (mem_filter.mp hy).2
  omega

theorem Pairing.tag_step (hx : x∈U) : tag f p (f x) ↔ (tag f p x ↔ p) := by
  by_cases hp : p
  · simp [tag,hp]
  have hn : f x≠x := fun h => hp (s.consistent _ hx h)
  have hw : (cell f x).Nonempty := ⟨x,mem_insert_self ..⟩
  have hc : pick (cell f x)∈cell f x := by rw [pick,dite_eq_left hw];exact Classical.choose_spec hw
  rw [tag,tag,s.same hx,or_iff_right hp,or_iff_right hp]
  rcases mem_insert.mp hc with h|h
  · rw [h]
    simp [hp,hn.symm]
  rw [mem_singleton.mp h]
  simp [hp,hn]

theorem Pairing.count : (table U f p).card=2^((U.card+1)/2) := by
  rw [←s.cell_count,←card_powerset]
  symm
  let paint (D : Finset (Finset ℂ)) := U.filter fun x => cell f x∈D ↔ tag f p x
  refine card_bij (fun D _ => paint D) ?_ ?_ ?_
  · intro D _
    refine mem_filter.mpr ⟨mem_powerset.mpr (filter_subset ..),?_⟩
    intro x hx
    rw [show paint D=U.filter (fun x => cell f x∈D ↔ tag f p x) from rfl,mem_filter,mem_filter,
      and_iff_right (s.maps _ hx),and_iff_right hx,s.same hx,s.tag_step hx]
    by_cases h : cell f x∈D <;> by_cases he : tag f p x <;> simp [h,he]
  · intro D hD E hE he
    ext a
    by_cases ha : a∈U.image (cell f)
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
      have ht : x∈paint D ↔ x∈paint E := by rw [he]
      simp only [paint,mem_filter,hx,true_and] at ht
      by_cases h : tag f p x
      · simpa [h] using ht
      rw [←not_iff_not]
      simpa [h] using ht
    exact iff_of_false (fun h => ha (mem_powerset.mp hD h)) (fun h => ha (mem_powerset.mp hE h))
  intro X hX
  obtain ⟨hs,hx⟩ := mem_filter.mp hX
  let D := (U.filter (fun x => x∈X ↔ tag f p x)).image (cell f)
  refine ⟨D,mem_powerset.mpr (image_mono _ (filter_subset ..)),?_⟩
  ext x
  by_cases hu : x∈U
  · have he : cell f x∈D ↔ (x∈X ↔ tag f p x) := by
      refine ⟨?_,fun h => mem_image_of_mem _ (mem_filter.mpr ⟨hu,h⟩)⟩
      intro h
      obtain ⟨y,hy,he⟩ := mem_image.mp h
      have hp := (mem_filter.mp hy).2
      rcases (s.equiv hu).mp he.symm with rfl|rfl
      · exact hp
      rw [hx x hu,s.tag_step hu] at hp
      by_cases h : p
      · simpa [h] using hp
      rw [←not_iff_not]
      simpa [h] using hp
    simp only [paint,mem_filter,hu,true_and,he]
    by_cases h : tag f p x <;> simp [h]
  exact iff_of_false (fun h => hu (mem_filter.mp h).1) (fun h => hu (mem_powerset.mp hs h))

end Opposite

end Directions.Corona
