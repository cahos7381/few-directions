module

public import Directions.Conic.WireFlood

/-!
# Counting windows crossing one of the protected angles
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

open Sweep Sweep.Equation Pencil
variable {H : Coeff} {Q : ℕ → ℂ} {F : ℕ → ℝ} {b₁ b₂ : Bool} {α β : ℝ} {f : Branch}

theorem depart_bound {D : ℕ → ℕ} (hm : ∀ i j, i≤j → j≤n → D i≤D j)
    (hn : r+k≤n) (hd : D n≤m) :
    ((range r).filter fun i => D i≠D (i+k)).card ≤ m*k := by
  let A := (range r).filter fun i => D i≠D (i+k)
  have hh (i) (hi : i∈A) : i<r ∧ D i < D (i+k) ∧ D i<m := by
    obtain ⟨hi,he⟩ := mem_filter.mp hi
    have hr := mem_range.mp hi
    have hl := lt_of_le_of_ne (hm i (i+k) (by omega) (by omega)) he
    exact ⟨hr,hl,hl.trans_le ((hm _ n (by omega) le_rfl).trans hd)⟩
  have hb : Set.MapsTo D ↑A ↑(range m) := fun i hi => mem_range.mpr (hh i hi).2.2
  have hf (v) (_ : v∈range m) : (A.filter fun i => D i=v).card≤k := by
    let C := A.filter fun i => D i=v
    rcases C.eq_empty_or_nonempty with he|he
    · change C.card≤k
      simp [he]
    let a := C.min' he
    have ha : a∈C := min'_mem _ he
    have hu := (hh a (mem_filter.mp ha).1).2.1
    have hs : C⊆Ico a (a+k) := by
      intro i hi
      refine mem_Ico.mpr ⟨min'_le _ _ hi,?_⟩
      have h := (hh i (mem_filter.mp hi).1).1
      by_contra! he
      have hh' := hm _ _ he (by omega)
      exact hu.not_ge (hh'.trans_eq ((mem_filter.mp hi).2.trans (mem_filter.mp ha).2.symm))
    simpa using card_le_card hs
  change A.card≤_
  rw [card_eq_sum_card_fiberwise hb]
  simpa only [sum_const,smul_eq_mul,card_range] using sum_le_sum hf

def Shield (H : Coeff) (p : ℂ) (F : ℕ → ℝ) (i : ℕ) :=
  ∀ a b, F i≤a → a≤b → b≤F (i+193) → PencilSigns H p a b

theorem unshielded (ho : Sorted F (r+193)) (H : Coeff) (p : ℂ) :
    ((range r).filter fun i => ¬Shield H p F i).card≤2316 := by
  obtain ⟨B,hb,hg⟩ := guard_six H p
  let D (j) := steps B (F j)
  have hm (i j) (hij : i≤j) (hj : j≤r+193) : D i≤D j := steps_mono B (ho.mono i j hij hj)
  have hd : D (r+193) ≤ 12 := by
    unfold D steps
    have hl := card_filter_le B (· ≤ F (r+193))
    have hr := card_filter_le B (· < F (r+193))
    omega
  apply le_trans _ (depart_bound hm (by omega : r+193≤r+193) hd)
  apply card_le_card
  intro i hi
  obtain ⟨hi,h⟩ := mem_filter.mp hi
  refine mem_filter.mpr ⟨hi,fun he => h ?_⟩
  intro a b ha hab hbb
  apply hg a b hab
  apply uncut_of_steps hab
  exact le_antisymm (steps_mono B hab)
    ((steps_mono B hbb).trans (he.symm.le.trans (steps_mono B ha)))

end Wiring

end Directions
