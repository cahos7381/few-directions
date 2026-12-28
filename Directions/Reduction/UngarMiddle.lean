module

public import Directions.Reduction.UngarReversal

/-!
# Points crossing the middle barrier
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Ungar

open scoped Classical
open Wiring Grid
variable {P A B V U : Finset ℂ} {x y z p q a b c : ℂ} {t u d : ℝ}
  {m n k i j l r s h : ℕ} {f g : ℂ → ℕ} {E : Finset ℕ}

def bottom (P : Finset ℂ) (h : ℕ) (f : ℂ → ℕ) := P.filter (fun x => f x < h)
def up (P : Finset ℂ) (h : ℕ) (f g : ℂ → ℕ) := bottom P h f \ bottom P h g
def amount (P : Finset ℂ) (h : ℕ) (i : ℕ) := (up P h (slot P i) (slot P (i+1))).card

theorem up_iff : x ∈ up P h f g ↔ x∈P ∧ f x < h ∧ h ≤ g x := by
  simp only [up,bottom,mem_sdiff,mem_filter]
  by_cases he : x ∈ P <;> simp [he]

theorem up_mem (hx : x ∈ up P h f g) : x∈P := (up_iff.mp hx).1

theorem Board.interval (hf : Board P f) (hr : r ≤ P.card) :
    (P.filter fun x => l ≤ f x ∧ f x < r).card = r-l := by
  have he : (P.filter fun x => l ≤ f x ∧ f x < r).image f = Ico l r := by
    ext t
    constructor
    · rintro ht
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
      exact mem_Ico.mpr (mem_filter.mp hx).2
    intro ht
    obtain ⟨x,hx,rfl⟩ := hf.get ((mem_Ico.mp ht).2.trans_le hr)
    exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,mem_Ico.mp ht⟩,rfl⟩
  rw [← card_image_of_injOn (hf.inj.mono (coe_subset.mpr (filter_subset ..))),he,Nat.card_Ico]

theorem Board.bottom (hf : Board P f) (hh : h ≤ P.card) :
    (Ungar.bottom P h f).card = h := by
  simpa [Ungar.bottom] using hf.interval (l:=0) hh

theorem Board.up_eq (hf : Board P f) (hg : Board P g) (hh : h ≤ P.card) :
    (up P h f g).card = (up P h g f).card := by
  unfold up
  rw [card_sdiff_comm (by rw [hf.bottom hh,hg.bottom hh])]

theorem Board.witness (hf : Board P f) (hh : P.card = 2*h)
    (hk : k ≤ (up P h f g).card) (hpos : 0 < k) :
    ∃ x∈up P h f g, f x + k ≤ h := by
  by_contra! hc
  have hs : up P h f g ⊆ P.filter fun x => h+1-k ≤ f x ∧ f x < h := by
    intro x hx
    obtain ⟨hx',ha,_⟩ := up_iff.mp hx
    have := hc x hx
    exact mem_filter.mpr ⟨hx',by omega,ha⟩
  have hu := card_le_card hs
  rw [hf.interval (by omega)] at hu
  omega

theorem Board.witness' (hf : Board P f) (hh : P.card = 2*h)
    (hk : k ≤ (up P h g f).card) (hpos : 0 < k) (hle : k ≤ h) :
    ∃ y∈up P h g f, h+k ≤ f y+1 := by
  by_contra! hc
  have hs : up P h g f ⊆ P.filter fun x => h ≤ f x ∧ f x < h+k-1 := by
    intro x hx
    obtain ⟨hx',_,ha⟩ := up_iff.mp hx
    have := hc x hx
    exact mem_filter.mpr ⟨hx',ha,by omega⟩
  have hu := card_le_card hs
  rw [hf.interval (by omega)] at hu
  omega

end Ungar

end Directions
