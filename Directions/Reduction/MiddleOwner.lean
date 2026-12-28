module

public import Directions.Reduction.MiddleSides

/-!
# The three possible pairs that can straddle a deleted median
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Median

open scoped Classical
open Wiring Ungar
variable {P Q A B V : Finset ℂ} {x y z p q a b c : ℂ}
  {m n k i j l r s h : ℕ} {f g : ℂ → ℕ} {E : Finset ℕ}

def middlePair (P : Finset ℂ) (h s : ℕ) (x y : ℂ) :=
  x∈P ∧ y∈P ∧ slot P s x+1=h ∧ slot P s y=h

theorem Full.owner (H : Full P h) (hs : s<2*h) (he : middlePair P h s x y) :
    tick P x y < 2*h ∧ s ∈ tiles P h (tick P x y) := by
  obtain ⟨hx,hy,hx',hy'⟩ := he
  have hm : s∈(range (2*h)).biUnion (tiles P h) := by rw [H.tiling];exact mem_range.mpr hs
  obtain ⟨i,hi,ht⟩ := mem_biUnion.mp hm
  obtain ⟨l,hl⟩ := H.reach (mem_range.mp hi) ht
  have ha := (hl.edge hx hy (ne_of_apply_ne (slot P s) (by omega))
    (by unfold near;omega) (by unfold near;omega)).at_tick
  rw [ha]
  exact ⟨mem_range.mp hi,ht⟩

theorem Sharp.owner (H : Sharp P h) (hp : p∈P) (hs : s<2*h)
    (he : middlePair (P.erase p) h s x y) :
    tick P x y < 2*h ∧ s ∈ tiles (P.erase p) h (tick P x y) := by
  rw [←H.tick_del hp]
  exact (H.full hp).owner hs he

theorem Sharp.pair_low (H : Sharp P h) (hp : p∈P) (hx : x∈P) (hy : y∈P)
    (hx' : slot P s x = h) (hy' : slot P s y = h+1) (hl : slot P s p < h) :
    middlePair (P.erase p) h s x y := by
  have h₁ := H.slot_del hp hx s
  have h₂ := H.slot_del hp hy s
  rw [ite_eq_left (by omega)] at h₁ h₂
  exact ⟨mem_erase.mpr ⟨ne_of_apply_ne (slot P s) (by omega),hx⟩,
    mem_erase.mpr ⟨ne_of_apply_ne (slot P s) (by omega),hy⟩,by omega,by omega⟩

theorem Sharp.pair_high (H : Sharp P h) (hp : p∈P) (hx : x∈P) (hy : y∈P)
    (hx' : slot P s x + 1 = h) (hy' : slot P s y = h) (hl : h < slot P s p) :
    middlePair (P.erase p) h s x y := by
  have h₁ := H.slot_del hp hx s
  have h₂ := H.slot_del hp hy s
  rw [ite_eq_right (by omega)] at h₁ h₂
  exact ⟨mem_erase.mpr ⟨ne_of_apply_ne (slot P s) (by omega),hx⟩,
    mem_erase.mpr ⟨ne_of_apply_ne (slot P s) (by omega),hy⟩,by omega,by omega⟩

theorem Sharp.pair_mid (H : Sharp P h) (hp : p∈P) (hx : x∈P) (hy : y∈P)
    (hx' : slot P s x + 1 = h) (hy' : slot P s y = h+1) (hl : slot P s p = h) :
    middlePair (P.erase p) h s x y := by
  have h₁ := H.slot_del hp hx s
  have h₂ := H.slot_del hp hy s
  rw [ite_eq_right (by omega)] at h₁
  rw [ite_eq_left (by omega)] at h₂
  exact ⟨mem_erase.mpr ⟨ne_of_apply_ne (slot P s) (by omega),hx⟩,
    mem_erase.mpr ⟨ne_of_apply_ne (slot P s) (by omega),hy⟩,by omega,by omega⟩

end Median

end Directions
