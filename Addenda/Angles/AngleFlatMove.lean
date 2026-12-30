module

public import Addenda.Angles.AngleFlatLive

/-!
# Perturbing one free angle while avoiding all new sum equalities
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace AngleFlat

open scoped Classical
open AngleGrid AngleRay AngleSieve Matrix
variable {n m r d b N M : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
  {p q z : Fin n → ℤ} {s : Finset (Fin n)} {i j : Fin n}
  {P : Finset (Fin n → ℤ)} {x y : Fin n → ℝ}
variable {i₁ i₂ i₃ i₄ : Fin (n+1)} {t : ℤ}
  {f g : Fin (n+1) → ℝ} {u v w : Fin (n+1) → ℤ}

def possible (n : ℕ) := (rows n).image fun p => p ∘ Fin.succ

def skip (s : Finset (Fin n)) (f : Fin (n+1) → ℝ) :=
  ∀ p∈possible n,∀ t : ℤ, |t|≤2 → up p ⬝ᵥ (f ∘ Fin.succ)=t → ∀ i∈s,p i=0

def banned (f : Fin (n+1) → ℝ) (i : Fin n) (p : Fin n → ℤ) (t : ℤ) :=
  f i.succ + ((t:ℝ)-up p ⬝ᵥ (f ∘ Fin.succ))/(p i:ℝ)

def avoid (f : Fin (n+1) → ℝ) (i : Fin n) :=
  (univ.image f) ∪ ((possible n ×ˢ Icc (-2:ℤ) 2).image (fun pt => banned f i pt.1 pt.2))

theorem update_dot (f : Fin (n+1) → ℝ) (i : Fin n) (α : ℝ) (p : Fin n → ℤ) :
    up p ⬝ᵥ (Function.update f i.succ α ∘ Fin.succ)=
      up p ⬝ᵥ (f ∘ Fin.succ) + (p i:ℝ)*(α-f i.succ) := by
  have he : Function.update f i.succ α ∘ Fin.succ =
      f ∘ Fin.succ + Pi.single i (α-f i.succ) := by
    ext j
    by_cases h : j=i <;> simp [h]
  rw [he,dotProduct_add,dotProduct_single]
  rfl

theorem skip.insert {α : ℝ} (hs : skip s f) (ha : α∉avoid f i) :
    skip (insert i s) (Function.update f i.succ α) := by
  intro p hp t ht he j hj
  rw [update_dot] at he
  have hn : p i=0 := by
    by_contra h
    have hn : (p i:ℝ)≠0 := by exact_mod_cast h
    apply ha
    apply mem_union_right
    refine mem_image.mpr ⟨(p,t),mem_product.mpr ⟨hp,mem_Icc.mpr (abs_le.mp ht)⟩,?_⟩
    change banned f i p t=α
    rw [banned,add_comm,←eq_sub_iff_add_eq,div_eq_iff hn]
    linarith
  rcases mem_insert.mp hj with rfl|h
  · exact hn
  rw [hn,Int.cast_zero,zero_mul,add_zero] at he
  exact hs p hp t ht he _ h

end AngleFlat

end Directions
