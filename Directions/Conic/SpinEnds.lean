module

public import Directions.Conic.JamisonNeighbors

/-!
# An extreme in the intermediate order is unmatched at one of the two slopes
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn

open scoped Classical Pointwise
open Wiring
variable {P Q V X : Finset ℂ} {A E : Finset ℂˣ} {s t v u : ℂˣ}
variable {x y z p q : ℂ} {a b c : ℝ} {i j k n m D W : ℕ} {F : PlaneMap}

theorem uncovered (hP : Regular P) (hx : x∈P)
    (hl : ∀ y∈P, place P (i+1) x≤place P (i+1) y) :
    x∈holes P i ∨ x∈holes P (i+1) := by
  by_contra! hn
  have h : active P i x := by_contra fun e => hn.1 (mem_filter.mpr ⟨hx,e⟩)
  have h' : active P (i+1) x := by_contra fun e => hn.2 (mem_filter.mpr ⟨hx,e⟩)
  obtain ⟨y,hy⟩ := h
  obtain ⟨z,hz⟩ := h'
  have hyz : y=z := by
    have hc := hP.swap hy
    have he := hP.swap hy.flip
    have ht := hP.swap hz
    have h₁ := hl _ hy.snd
    have h₂ := hl _ hz.snd
    exact hP.place_inj (i+1) hy.snd hz.snd (by omega)
  exact Nat.succ_ne_self _ ((hyz ▸ hy : Edge P i x z).index hz).symm

theorem vacancies_lower (hP : Regular P) (hn : 0<P.card) (i : ℕ) : 2≤vacancies P i := by
  obtain ⟨x,hx,he⟩ := P.exists_min_image (place P (i+1)) (card_pos.mp hn)
  obtain ⟨j,hj⟩ := even_steps hP i
  obtain ⟨k,hk⟩ := even_steps hP (i+1)
  unfold vacancies
  rcases uncovered hP hx he with h|h
  · have := card_pos.mpr (show (holes P i).Nonempty from ⟨x,h⟩)
    omega
  have := card_pos.mpr (show (holes P (i+1)).Nonempty from ⟨x,h⟩)
  omega

end Turn

end Directions
