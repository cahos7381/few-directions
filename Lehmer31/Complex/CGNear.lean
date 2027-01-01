/-
Few Directions Project. Apache-2.0.
-/
module

public import Lehmer31.Complex.CGBase

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

/-! Nearly invariant sets for a finite family of complex affine maps. -/

variable {A B : Finset ℂ} {r s : ℕ} {f g : ℂ → ℂ} {q a b t : ℂ}

def Near (A : Finset ℂ) (r : ℕ) (f : ℂ → ℂ) : Prop :=
  Function.Injective f ∧ (A.image f \ A).card ≤ r

namespace Near

theorem mono (hf : Near A r f) (h : r ≤ s) : Near A s f := ⟨hf.1,hf.2.trans h⟩

theorem comp (hf : Near A r f) (hg : Near A s g) : Near A (r+s) (f ∘ g) := by
  refine ⟨hf.1.comp hg.1,?_⟩
  have hs : A.image (f ∘ g) \ A ⊆ (A.image f \ A) ∪ (A.image g \ A).image f := by
    intro x hx
    obtain ⟨hx,hx'⟩ := mem_sdiff.mp hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    by_cases hu : g y ∈ A
    · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_image_of_mem _ hu,hx'⟩)
    exact mem_union_right _ (mem_image_of_mem _ (mem_sdiff.mpr ⟨mem_image_of_mem _ hy,hu⟩))
  exact (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add hf.2 (card_image_le.trans hg.2)))

theorem refl (A : Finset ℂ) : Near A 0 id :=
  ⟨Function.injective_id,by simp⟩

theorem pow (hf : Near A r f) (n : ℕ) : Near A (n*r) (f^[n]) := by
  induction n with
  | zero => rw [Nat.zero_mul];exact refl _
  | succ n ih => rw [Nat.succ_mul,Function.iterate_succ];exact ih.comp hf

theorem inv (hf : Near A r f) (hl : Function.LeftInverse g f) (hr : Function.RightInverse g f) :
    Near A r g := by
  refine ⟨hr.injective,?_⟩
  have he : (A.image g ∩ A).image f = A.image f ∩ A := by
    ext x
    constructor
    · intro hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      obtain ⟨hy,hy'⟩ := mem_inter.mp hy
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
      exact mem_inter.mpr ⟨mem_image_of_mem _ hy',by rwa [hr]⟩
    intro hx
    obtain ⟨hx,hx'⟩ := mem_inter.mp hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact mem_image.mpr ⟨y,mem_inter.mpr ⟨mem_image.mpr ⟨_,hx',hl y⟩,hy⟩,rfl⟩
  have hi := congrArg card he
  rw [card_image_of_injective _ hf.1] at hi
  have hu := card_sdiff_add_card_inter (A.image g) A
  have hv := card_sdiff_add_card_inter (A.image f) A
  rw [card_image_of_injective _ hr.injective,hi] at hu
  rw [card_image_of_injective _ hf.1] at hv
  have := hf.2
  omega

end Near

def Moves (A : Finset ℂ) (s : ℕ) (B : Finset ℂ) : Prop :=
  ∀ t∈B, Near A s (fun x => x+t)

theorem shift (hf : Near A r f) (hg : Near A s g) (hs : Function.Surjective g)
    (h : ∀ x, f x = g x + t) : Near A (r+s) (fun x => x+t) := by
  let e := Equiv.ofBijective g ⟨hg.1,hs⟩
  have he := hg.inv (g := e.symm) e.symm_apply_apply e.apply_symm_apply
  have hu : f ∘ e.symm = fun x => x+t := by
    funext x
    rw [Function.comp_apply,h]
    exact congrArg (· + t) (e.apply_symm_apply x)
  rw [←hu]
  exact hf.comp he

theorem onto (hq : q ≠ 0) (b : ℂ) : Function.Surjective (fun x : ℂ => q*x+b) := by
  intro y
  exact ⟨(y-b)/q,by dsimp only; rw [mul_div_cancel₀ _ hq,sub_add_cancel]⟩


theorem survivors (h : Near A r (fun z => z+t)) :
    A.card - r ≤ (A.filter fun x => x+t ∈ A).card := by
  let U := A.image fun x => x+t
  have he : U ∩ A = (A.filter fun x => x+t ∈ A).image (fun x => x+t) := by
    ext z
    constructor
    · intro hz
      obtain ⟨hu,hz⟩ := mem_inter.mp hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
      exact mem_image_of_mem _ (mem_filter.mpr ⟨hx,hz⟩)
    intro hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨hx,hu⟩ := mem_filter.mp hx
    exact mem_inter.mpr ⟨mem_image_of_mem _ hx,hu⟩
  have hd : (U \ A).card ≤ r := h.2
  have hm : U.card = A.card := card_image_of_injective _ h.1
  have hs := card_sdiff_add_card_inter U A
  rw [he,card_image_of_injective _ h.1,hm] at hs
  omega

end ComplexGap

end Directions.Critical
