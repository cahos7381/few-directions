/-
Few Directions Project. Apache-2.0.
-/
module

public import Directions.NearMinimum.LinearPrincipal

/-!
# Separating the number of exceptional pairs from the grid parameter

The grid can be chosen finer than required by the ambient direction
bound. This gives a lower bound close to one extra full fan per pair.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Directions.BandGap.Lift.CapSharp

open LinearBound
variable {P A B I : Finset ℂ} {D R z n m a : ℕ}

theorem scaled (hd : D ≤ R) (z : ℕ) :
    R*(4*D*(z/(8*R)) + D*D*(z/(8*R^2))) ≤ D*z := by
  have h₁ := Nat.mul_le_mul_left D (Nat.div_mul_le_self z (8*R))
  have h₂ := Nat.mul_le_mul_left D (Nat.div_mul_le_self z (8*R^2))
  have h₃ := Nat.mul_le_mul_left (R*D) (Nat.mul_le_mul_right (z/(8*R^2)) hd)
  linarith only [h₁,h₂,h₃,Nat.zero_le (D*z)]

theorem gain (h : Intersections A B R) (hd : 0 < R)
    (hg : General A) (hs : A ⊆ P) (hb : B ⊆ P \ A)
    (hi : I ⊆ B) (hu : Set.InjOn symmetry ↑I) (hc : I.card ≤ R) :
    2*R*((codes A).card+I.card*A.card) ≤ 2*R*(codes P).card + I.card*(codes A).card := by
  let F (p : ℂ) := A.image (fan p)
  have he (p) (hp : p ∈ I) : p ∈ P ∧ p ∉ A := mem_sdiff.mp (hb (hi hp))
  have ht (p) (hp : p ∈ I) : (F p ∩ codes A).card ≤ (codes A).card/(8*R) := by
    rw [Nat.le_div_iff_mul_le (by positivity),mul_comm]
    exact h.chord _ (hi hp)
  have ha (p) (hp : p ∈ I) : A.card ≤ (F p).card + (codes A).card/(8*R) :=
    (fan_loss hg (he p hp).2).trans (Nat.add_le_add_left (ht p hp) _)
  have hr (p) (hp : p ∈ I) (q) (hq : q ∈ I) (hn : p ≠ q) :
      (F p ∩ F q).card ≤ (codes A).card/(8*R^2) := by
    rw [Nat.le_div_iff_mul_le (by positivity),mul_comm]
    exact h.double _ (hi hp) _ (hi hq) (fun he => hn (hu hp hq he))
  have hsub : codes A ∪ I.biUnion F ⊆ codes P := by
    refine union_subset (codes_mono hs) ?_
    intro d hh
    obtain ⟨p,hp,hh⟩ := mem_biUnion.mp hh
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hh
    exact code_sub_mem (hs hx) (he _ hp).1 (fun h => (he _ hp).2 (h ▸ hx))
  have hx := Nat.mul_le_mul_left R (union_bound _ _ ha ht hr)
  have hy := Nat.mul_le_mul_left (2*R) (card_le_card hsub)
  linarith only [hx,hy,scaled hc (codes A).card]

theorem chord_lower (hg : General A) (ha : 0 < A.card) :
    A.card ≤ (codes A).card + 1 := by
  obtain ⟨p,hp⟩ := card_pos.mp ha
  have hx : (A.erase p).image (fan p) ⊆ codes A := by
    intro d hh
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hh
    exact code_sub_mem (mem_erase.mp hx).2 hp (mem_erase.mp hx).1
  have hc := card_le_card hx
  rw [card_image_of_injOn (hg.fan_injective hp (erase_subset ..)
    (notMem_erase _ _))] at hc
  have := card_erase_add_one hp
  omega

theorem price (hr : D+1 ≤ R) (hn : 9000000*R^7 ≤ n) :
    2*R*((D+1)*(2*D+1)+1) < n := by
  have h₁ := Nat.mul_le_mul hr (show 2*D+1 ≤ 2*R by omega)
  have h₂ := Nat.one_le_pow 2 R (by omega)
  have h₃ := Nat.pow_le_pow_right (show 0 < R by omega) (by decide : 3 ≤ 7)
  have h₄ := Nat.one_le_pow 7 R (by omega)
  linarith only [Nat.mul_le_mul_left (2*R) h₁,Nat.mul_le_mul_left (2*R) h₂,h₃,h₄,hn]

theorem exceeds (hr : D+1 ≤ R) (hn : 9000000*R^7 ≤ n)
    (ha : n ≤ a+2*D+1) (hs : a ≤ n) (hz : a ≤ z+1)
    (hg : 2*R*(z+D*a) ≤ 2*R*m+D*z) :
    2*R*(D+1)*n < 2*R*m + (D+1)*n := by
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le (show D ≤ 2*R by omega)
  have hx : 2*R*(D+1)*a ≤ 2*R*m+D*n+2*R := by
    linarith only [hg,Nat.mul_le_mul_left t hz,Nat.mul_le_mul_left D hs,
      congrArg (· * a) ht,congrArg (· * z) ht,ht,Nat.zero_le D]
  linarith only [hx,Nat.mul_le_mul_left (2*R*(D+1)) ha,price hr hn]

end Directions.BandGap.Lift.CapSharp
