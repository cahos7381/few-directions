module

public import Addenda.Configurations.TightPair

/-!
# Counting the other sites seen by a label in each direction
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

def crowd (S : Finset ι) (x : ι → ℂ) (i : ι) := S.filter fun k => x k=x i

def others (S : Finset ι) (x : ι → ℂ) (i : ι) := S.filter fun k => x k≠x i

def views (S : Finset ι) (x y : ι → ℂ) (i : ι) (d : ℂ) :=
  (others S x i).filter fun k => Gauge.slope x y k i=d

theorem crowd_mem (hi : i∈S) (x : ι → ℂ) : i∈crowd S x i :=
  mem_filter.mpr ⟨hi,rfl⟩

theorem crowd_pos (hi : i∈S) (x : ι → ℂ) : 0 < (crowd S x i).card :=
  card_pos.mpr ⟨_,crowd_mem hi x⟩

theorem crowd_one (hi : i∈S) : (crowd S x i).card = 1 ↔ isolated S x i := by
  refine ⟨?_,?_⟩
  · intro h j hj he
    obtain ⟨k,hk⟩ := card_eq_one.mp h
    have ha := crowd_mem hi x
    have hb : j∈crowd S x i := mem_filter.mpr ⟨hj,he.symm⟩
    rw [hk,mem_singleton] at ha hb
    exact ha.trans hb.symm
  intro h
  apply card_eq_one.mpr
  refine ⟨i,?_⟩
  ext k
  exact ⟨fun hk => mem_singleton.mpr (h k (mem_filter.mp hk).1
    (mem_filter.mp hk).2.symm).symm,fun hk => (mem_singleton.mp hk).symm ▸ crowd_mem hi x⟩

theorem view_count (hi : i∈S) (x y : ι → ℂ) :
    (crowd S x i).card + (∑ d∈dirs S x y, (views S x y i d).card) = S.card := by
  have he : Set.MapsTo (fun k => Gauge.slope x y k i) ↑(others S x i) ↑(dirs S x y) :=
    fun _ hk => here (mem_filter.mp hk).1 hi (mem_filter.mp hk).2
  unfold views
  rw [←card_eq_sum_card_fiberwise he]
  exact card_filter_add_card_filter_not ..

theorem lane_card (hc : Chart S x y) (hi : i∈S) (d : ℂ) :
    (lane S x y d i).card = (crowd S x i).card + (views S x y i d).card := by
  have he : lane S x y d i = crowd S x i ∪ views S x y i d := by
    ext k
    simp only [lane,row_mem,crowd,views,others,mem_union,mem_filter,height_eq]
    by_cases hk : k∈S
    · by_cases he : x k=x i
      · simp [he,hk,along,hc.sep k hk i hi he]
      simp [hk,he,Gauge.slope_eq he]
    simp [hk]
  rw [he,card_union_of_disjoint]
  apply disjoint_left.mpr
  intro k hk hf
  exact (mem_filter.mp (mem_filter.mp hf).1).2 (mem_filter.mp hk).2

theorem views_pos (hi : i∈S) :
    0 < (views S x y i d).card ↔ holds (lane S x y d i) x := by
  rw [card_pos]
  constructor
  · intro h
    obtain ⟨k,hk⟩ := h
    obtain ⟨hk,he⟩ := mem_filter.mp hk
    obtain ⟨hk,hn⟩ := mem_filter.mp hk
    exact ⟨k,row_mem.mpr ⟨hk,height_eq.mpr ((Gauge.slope_eq hn).mp he)⟩,i,self hi ..,hn⟩
  intro hh
  obtain ⟨k,hk,hn,he⟩ := partner hi hh
  rw [Parcel.symm] at he
  exact ⟨k,mem_filter.mpr ⟨mem_filter.mpr ⟨hk,hn.symm⟩,he⟩⟩

theorem meets_some (hc : Chart S x y) (hi : i∈S) :
    ∃ d∈dirs S x y, holds (lane S x y d i) x := by
  obtain ⟨k,hk,hn⟩ : ∃ k∈S, x k≠x i := by
    by_contra! he
    exact hc.spans.one_var _ he
  exact ⟨_,here hk hi hn,(views_pos hi).mp (card_pos.mpr
    ⟨k,mem_filter.mpr ⟨mem_filter.mpr ⟨hk,hn⟩,rfl⟩⟩)⟩

theorem lane_of_equal (hc : Chart S x y) (hi : i∈S) (hj : j∈S) (he : x i=x j)
    (d : ℂ) : j∈lane S x y d i := by
  exact row_mem.mpr ⟨hj,by simp [height,he,hc.sep i hi j hj he]⟩

end Tight

end Directions
