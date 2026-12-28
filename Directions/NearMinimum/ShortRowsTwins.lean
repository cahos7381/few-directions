module

public import Directions.NearMinimum.ShortRowsScale

/-!
# There are at most two rows of any side pattern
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

def twins (I : Finset ℕ) (T : ℕ → Tri) (i : ℕ) :=
  I.filter (fun j => sides (T j)=sides (T i))

namespace Narrow
variable (c₀ : Narrow P I T s)
include c₀

theorem twins_le (hi : i ∈ I) : (twins I T i).card ≤ 2 := by
  have hh : ((twins I T i).erase i).card ≤ 1 := by
    apply card_le_one.mpr
    intro j hj k hk
    obtain ⟨hj',hj⟩ := mem_erase.mp hj
    obtain ⟨hk',hk⟩ := mem_erase.mp hk
    obtain ⟨hj,hs⟩ := mem_filter.mp hj
    obtain ⟨hk,ht⟩ := mem_filter.mp hk
    by_contra hn
    have h₁ := c₀.reverse hi hj hj'.symm hs.symm
    have h₂ := c₀.reverse hi hk hk'.symm ht.symm
    have h₃ := c₀.reverse hj hk hn (hs.trans ht.symm)
    rw [h₁,h₂] at h₃
    have hn := sub_ne_zero.mpr (c₀.proper _ hi).2.2.2.1.symm
    simp only [neg_one_smul,neg_neg] at h₃
    exact hn (neg_eq_self.mp h₃)
  have he := card_erase_add_one (show i ∈ twins I T i from mem_filter.mpr ⟨hi,rfl⟩)
  omega

theorem third (hi : i ∈ I) (hr : 3≤I.card) : ∃ j ∈ I, sides (T i)≠sides (T j) := by
  obtain ⟨j,hj,hj'⟩ := exists_mem_notMem_of_card_lt_card
    (show (twins I T i).card<I.card from (c₀.twins_le hi).trans_lt hr)
  exact ⟨j,hj,fun h => hj' (mem_filter.mpr ⟨hj,h.symm⟩)⟩

theorem reflected (hi : i ∈ I) (hj : j ∈ I) (hne : i≠j)
    (hs : sides (T i)=sides (T j)) (hp : p ∈ P)
    (hn : p ∉ (T i).pts) (hm : q ∉ (T j).pts) (he : ink (T i) p=ink (T j) q) :
    q=(T i).a+(T j).a-p := by
  have ht := rescale c₀.gen (c₀.proper _ hi) hp hn hm (c₀.reverse hi hj hne hs)
    ((ink_eq hn hm).mpr he)
  rw [neg_one_smul] at ht
  linear_combination (norm:=abel) ht

end Narrow

end CompleteViews

end Directions
