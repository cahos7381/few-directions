module

public import Addenda.Configurations.TightAbsent

/-!
# A major direction has only one occupied row
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Tight

open scoped Classical
open Gauge Parcel Atlas Spectrum
variable {ι : Type} {S A B : Finset ι} {x y z u v : ι → ℂ} {i j k l : ι}
  {a b c d t : ℂ} {D E : Finset ℂ} {n m r : ℕ}

variable {M : ℂ → ℕ} {F : ℂ → Finset ℂ} {o p q r₁ r₂ : ι}
variable {f : ℂ → ℂ}

theorem Border.unique (h : Border S x y M) (hd : d∈dirs S x y)
    (hm : M d=(dirs S x y).card) (hi : i∈S) (hj : j∈S)
    (h₁ : holds (lane S x y d i) x) (h₂ : holds (lane S x y d j) x) :
    height x y d i = height x y d j := by
  by_contra hn
  have he : Disjoint (lane S x y d i) (lane S x y d j) := by
    apply disjoint_left.mpr
    intro k hk hk'
    exact hn ((row_mem.mp hk).2.symm.trans (row_mem.mp hk').2)
  have ht := card_le_card (union_subset (row_sub S x y d (height x y d i))
    (row_sub S x y d (height x y d j)))
  rw [card_union_of_disjoint he,h.full hd hi h₁,h.full hd hj h₂] at ht
  have := h.size
  omega

theorem Border.maximal (h : Border S x y M) (hd : d∈dirs S x y)
    (hm : M d=(dirs S x y).card) (hi : i∈S)
    (h₁ : holds (lane S x y d i) x) (hj : j∈S) (hw : 2≤(crowd S x j).card) :
    j∈lane S x y d i := by
  have := h.lower
  exact row_mem.mpr ⟨hj,h.unique hd hm hj hi (h.active hj hw hd (by omega)) h₁⟩

theorem Border.external (h : Border S x y M) (hd : d∈dirs S x y)
    (hm : M d=(dirs S x y).card) (hi : i∈S)
    (h₁ : holds (lane S x y d i) x) (hj : j∈S) (hj' : j∉lane S x y d i) :
    (crowd S x j).card=1 := by
  have hn : ¬2≤(crowd S x j).card := fun hw => hj' (h.maximal hd hm hi h₁ hj hw)
  have := crowd_pos hj x
  omega

theorem Border.outside_card (h : Border S x y M) (hd : d∈dirs S x y)
    (hm : M d=(dirs S x y).card) (hi : i∈S) (h₁ : holds (lane S x y d i) x) :
    3 ≤ (S \ lane S x y d i).card := by
  rw [card_sdiff_of_subset (row_sub ..),h.full hd hi h₁,hm]
  have := h.lower
  have := h.size
  omega

theorem every_dir (hd : d∈dirs S x y) : ∃ i∈S, holds (lane S x y d i) x := by
  obtain ⟨i,hi,j,hj,hij,rfl⟩ := mem_dirs.mp hd
  exact ⟨j,hj,(views_pos hj).mp (card_pos.mpr
    ⟨i,mem_filter.mpr ⟨mem_filter.mpr ⟨hi,hij⟩,rfl⟩⟩)⟩

theorem proj_nonzero (ho : Ortho S u v) (a : ℂ) : ∃ i∈S, proj u v a i ≠ 0 := by
  by_contra! h
  have he := ho.proj_power a
  have ht : power S (proj u v a)=0 := sum_eq_zero fun i hi => by rw [h i hi,map_zero]
  have := normSq_nonneg a
  linarith

end Tight

end Directions
