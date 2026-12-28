module

public import Directions.NearMinimum.WireLocal

/-!
# Consecutive good positions determine the same conic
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

theorem across_shift (P : Finset ℂ) (s : ℕ) (p : ℂ) (i : ℕ) :
    across P (s+1) p i = across P s p (i+1) := by
  rw [across,across,show s+1+i=s+(i+1) by omega]

theorem Tied.join (hP : Regular P) (h : Good P s p)
    (hx : Tied P s p X) (hy : Tied P (s+1) p Y) : X=Y := by
  let Q := (range 4).image fun i => across P s p (i+2)
  have hq : Q.card=4 := by
    have hi : Set.InjOn (fun i => across P s p (i+2)) ↑(range 4) := by
      intro i hi j hj he
      have hi := mem_range.mp hi
      have hj := mem_range.mp hj
      exact Nat.add_right_cancel (h.different (by omega) (by omega) he)
    rw [show Q=(range 4).image (fun i => across P s p (i+2)) from rfl,card_image_of_injOn hi,card_range]
  have hp : p∉Q := by
    intro hp
    obtain ⟨i,hi,he⟩ := mem_image.mp hp
    exact (h.vertical (show i+2<6 by have := mem_range.mp hi;omega)).ne he.symm
  have hh : insert p Q ⊆ X∩Y := by
    refine insert_subset (mem_inter.mpr ⟨hx.root,hy.root⟩) ?_
    intro x he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp he
    have hi := mem_range.mp hi
    exact mem_inter.mpr ⟨hx.holds (i+1) (by omega),by
      rw [←across_shift P s p (i+1)]
      exact hy.holds _ (by omega)⟩
  apply hx.full.same hP.gen hy.full
  exact (show 5≤(insert p Q).card by rw [card_insert_of_notMem hp,hq]).trans (card_le_card hh)

def whole (P : Finset ℂ) (s r : ℕ) (p : ℂ) := ∀ i<r, Good P (s+i) p


namespace Regular
variable (hP : Regular P)
include hP

theorem interval (h : whole P s r p) (hi : i<r) (hx : Tied P s p X) : Tied P (s+i) p X := by
  induction i with
  | zero => exact hx
  | succ i ih =>
    obtain ⟨Y,hy⟩ := hP.local_conic (h (i+1) hi)
    have he := Tied.join hP (h i (by omega)) (ih (by omega)) hy
    exact he.symm ▸ hy

theorem rich (h : whole P s r p) (hr : 0<r) :
    ∃ X, Full P X ∧ r≤X.card ∧ p∈X ∧ next P (s+1) p∈X := by
  obtain ⟨X,hx⟩ := hP.local_conic (h 0 hr)
  let f (i : ℕ) := next P (s+i+1) p
  have hf (i) (hi : i∈range r) : Edge P (s+i+1) p (f i) :=
    (h i (mem_range.mp hi)).vertical (by decide : 1<6)
  have hin : Set.InjOn f ↑(range r) := by
    intro i hi j hj he
    have h' := hf i hi
    rw [he] at h'
    exact Nat.add_left_cancel (Nat.add_right_cancel (h'.index (hf j hj)))
  have hs : (range r).image f⊆X := image_subset_iff.mpr fun i hi =>
    (hP.interval h (mem_range.mp hi) hx).holds 0 (by decide)
  refine ⟨X,hx.full,?_,hx.root,hx.holds 0 (by decide)⟩
  simpa only [card_image_of_injOn hin,card_range] using card_le_card hs

end Regular

end Wiring

end Directions
