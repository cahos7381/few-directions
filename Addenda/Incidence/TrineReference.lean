module

public import Addenda.Limits.Quartic

/-!
# A code attached to an unordered triple of roots
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Trace

open Corners Trim LinearBound
open scoped Classical

namespace Trine

open Atoms Frequency Tangencies Generic
variable {O P A B X Y : Finset ℂ} {h n m k j d K : ℕ} {S T : Finset Mark}
variable {p q u v r x y z t w : ℂ} {a c : Mark} {W : ℂ → ℕ}
variable {e f : ℂ → ℤ} {L : Mark → ℂ → ℤ} {τ : ℂ → ℂ} {d' : ℤ}
variable {D : ℂ → ℤ} {s : ℂ → ℂ}
variable {i j' k' : Mark} {a' b c' : ℂ}

abbrev Clear (Y : Finset ℂ) := Dissociated Y 3

def key (Y : Finset ℂ) := -(productOf Y*(∑ y ∈ Y, y⁻¹))/(∑ y ∈ Y, y)

structure TripleSet (h : ℕ) (Y : Finset ℂ) : Prop where
  pos : 0 < h
  ev : Even h
  sub : Y ⊆ roots h
  clean : Clear Y

namespace TripleSet

variable (Q : TripleSet h Y)
include Q

theorem reference : Ref h conductor (key Y) Y (productOf Y) := by
  have hs := Q.clean.size
  have hn := Q.clean.nonzero (by decide) Q.pos Q.sub (Subset.refl _) (card_pos.mp (by omega))
  refine ⟨Q.pos,by decide,Q.sub,products Q.pos Q.sub,?_,?_,hn⟩
  · rw [hs]
    exact fun k hk ht => full_cover _ hk (show k ≤ 8*4 by omega)
  rw [moment,key,div_mul_cancel₀ _ hn,neg_add_cancel]

theorem unit : ‖key Y‖ = 1 := by
  have hv : (∑ y ∈ Y, y⁻¹) = conj (∑ y ∈ Y, y) := by
    rw [map_sum]
    refine sum_congr rfl fun y hy => ?_
    exact inv_eq_of_mul_eq_one_right (unit_conj (roots_unit Q.pos (Q.sub hy)))
  rw [key,norm_div,norm_neg,norm_mul,roots_unit Q.pos Q.reference.base,hv,norm_conj,one_mul,
    div_self (norm_ne_zero_iff.mpr Q.reference.ne)]

theorem start (b : Tile h (key Y) X r W) :
    ∃ L, Chart 3 h (key Y) Y X r W L := by
  obtain ⟨u,hu,L,hl⟩ := lift Q.reference b
  exact ⟨L,Q.reference,b,Q.clean,u,hu,hl⟩

end TripleSet

abbrev Study (h : ℕ) (Y X : Finset ℂ) (r : ℂ) (W : ℂ → ℕ) (L : Mark → ℂ → ℤ) :=
  Chart 3 h (key Y) Y X r W L

def probe (z y : ℂ) : ℂ := (if y=z then -1 else 1)/y

theorem probe_sound (hn : sound Y id) (z : ℂ) : sound Y (probe z) := by
  intro y hy
  exact div_ne_zero (by split <;> norm_num) (hn y hy)

theorem probe_sum (hc : Y.card=3) (hn : sound Y id) (ht : t ∈ Y) (hz : z ∈ Y.erase t) :
    ∑ y ∈ Y.erase t, y*probe z y = 0 := by
  have he (i) (hi : i ∈ Y.erase t) : i*probe z i = if i=z then (-1:ℂ) else 1 := by
    rw [probe,mul_div_cancel₀ _ (show i≠0 from hn _ (mem_erase.mp hi).2)]
  rw [sum_congr rfl he,←add_sum_erase _ _ hz,ite_eq_left rfl,sum_congr rfl
    (show ∀ i ∈ (Y.erase t).erase z, (if i=z then (-1:ℂ) else 1)=1
      from fun i hi => ite_eq_right (mem_erase.mp hi).1),sum_const,card_erase_of_mem hz,
    card_erase_of_mem ht,hc]
  norm_num

end Trine

end Trace

end Directions
