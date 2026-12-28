module

public import Directions.NearMinimum.GapRowsSquares

/-!
# How many equal-size squares can miss the same products?
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace CompleteViews

open Views Views.Spread Observers LinearBound CompleteViews Corners
open scoped Classical

variable {P A B X Y S E U W : Finset ℂ} {a b : Tri} {x y z p q u v : ℂ}
    {I J M : Finset ℕ} {T : ℕ → Tri} {i j n m r D H L N Q C k t s d g l : ℕ}
    {f : ℂ → Prop} {F : PlaneMap} {e e' : ℕ × ℂ}
    {R R' : Finset Color}

variable {G : Type*} [CommGroup G] {α β γ δ : G}
namespace Board
variable {e₀ : G × G} {w₀ : Color}
open scoped Pointwise
variable {A' B' Y' X' W' S' : Finset G} {a' b' x' y' z' : G}

variable {U' V' H' M' Q' R' : Finset G} {u' v' m' q' : G}

theorem invite (hw : ∀ x ∈ A', q' ∈ translate (x*x) V') :
    translate q' (doubles A')⁻¹ ⊆ V' := by
  intro t ht
  obtain ⟨w,hw',rfl⟩ := mem_translate_iff.mp ht
  obtain ⟨z,hz,rfl⟩ := mem_inv.mp hw'
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  simpa only [div_eq_mul_inv] using shifted.mp (hw x hx)

theorem dense_cap (hv : V'.card=3) (hw : ∀ x ∈ A', q' ∈ translate (x*x) V') :
    (doubles A').card ≤ 3 := by
  have := card_le_card (invite hw)
  rwa [card_translate,card_inv,hv] at this

theorem double_cap (hg : IsFiniteSubgroup H') (hv : V'.card=3) (ha : A' ⊆ H')
    (hn : ¬3∣H'.card) (hq : 2≤Q'.card) (hw : ∀ x ∈ A', Q' ⊆ translate (x*x) V') :
    (doubles A').card ≤ 2 := by
  obtain ⟨q,hq,r,hr,he⟩ := one_lt_card.mp hq
  have ht (t) (h : t ∈ Q') :=
    invite (A':=A') (V':=V') (q':=t) (fun x hx => hw x hx h)
  have h₁ := card_le_card (ht q hq)
  rw [card_translate,card_inv,hv] at h₁
  by_contra! h
  have h₂ (t) (h : t ∈ Q') : translate t (doubles A')⁻¹=V' :=
    eq_of_subset_of_card_le (ht t h) (by rw [card_translate,card_inv,hv];omega)
  have h₃ : (doubles A')⁻¹ ⊆ H' := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_inv.mp hx
    exact hg.inv_mem (doubles_sub hg ha hy)
  have h₄ : ((doubles A')⁻¹).card=3 := by rw [card_inv];omega
  have hh := (prime_cycle hg h₃ (by rw [h₄];exact Nat.prime_three) he
    ((h₂ q hq).trans (h₂ r hr).symm)).1
  exact hn (h₄ ▸ hh)

theorem triple_cap (hg : IsFiniteSubgroup H') (hv : V'.card=3) (hs : V' ⊆ H')
    (hn : ¬3∣H'.card) (hq : 3≤Q'.card) (hw : ∀ x ∈ A', Q' ⊆ translate (x*x) V') :
    (doubles A').card ≤ 1 := by
  have ht (t) (h : t ∈ doubles A') : Q'=translate t V' := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    exact eq_of_subset_of_card_le (hw x hx) (by rwa [card_translate,hv])
  apply card_le_one.mpr
  intro x hx y hy
  by_contra he
  have h₁ := (prime_cycle hg hs (by rw [hv];exact Nat.prime_three) he
    ((ht x hx).symm.trans (ht y hy))).1
  exact hn (hv ▸ h₁)

theorem unpunctured (hg : IsFiniteSubgroup H') (hsq : SquareBound G) (ha : A' ⊆ H')
    (hv : V'.card=3) (hs : V' ⊆ H') (hk : 1≤k) (hk' : k≤3)
    (hq : k≤Q'.card) (hw : ∀ x ∈ A', Q' ⊆ translate (x*x) V') :
    A'.card ≤ ordinary H'.card k := by
  apply (square_ways hg hsq ha).trans (Nat.mul_le_mul_left _ ?_)
  obtain ⟨q,hq'⟩ := card_pos.mp (hk.trans hq)
  have ht := dense_cap (A':=A') hv (fun _ h => hw _ h hq')
  unfold slots
  split
  · exact ht
  next hn =>
    by_cases h : 3≤k
    · have := triple_cap hg hv hs hn (h.trans hq) hw
      omega
    by_cases h' : 2≤k
    · have := double_cap hg hv ha hn (h'.trans hq) hw
      omega
    omega

end Board

end CompleteViews

end Directions
