module

public import Addenda.Configurations.TightDouble

/-!
# Two distinct sites of multiplicity one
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

theorem crowd_sub (hc : Chart S x y) (hi : i∈S) (d : ℂ) :
    crowd S x i ⊆ lane S x y d i :=
  fun _ hk => lane_of_equal hc hi (mem_filter.mp hk).1 (mem_filter.mp hk).2.symm d

theorem disjoint_crowd (hn : x i≠x j) : Disjoint (crowd S x i) (crowd S x j) :=
  disjoint_left.mpr fun _ hi hj => hn ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2)

theorem near_pair (hc : Chart S x y) (hi : i∈S) (hj : j∈S)
    (hd : along x y d i j) (hn : x i≠x j) :
    (crowd S x i).card+(crowd S x j).card ≤ (lane S x y d i).card := by
  have he : lane S x y d j = lane S x y d i := by
    unfold lane
    rw [height_eq.mpr hd]
  rw [←card_union_of_disjoint (disjoint_crowd hn)]
  exact card_le_card (union_subset (crowd_sub hc hi d) (he ▸ crowd_sub hc hj d))

theorem row_singleton (hc : Chart S x y) (hi : i∈S)
    (hh : holds (lane S x y d i) x) (h : (lane S x y d i).card<4) :
    ∃ k∈lane S x y d i, (crowd S x k).card = 1 := by
  by_cases hw : (crowd S x i).card=1
  · exact ⟨i,self hi ..,hw⟩
  obtain ⟨j,hj,hn,he⟩ := partner hi hh
  have hu := (Gauge.slope_eq hn).mp he
  have ht := near_pair hc hi hj hu hn
  have := crowd_pos hi x
  have := crowd_pos hj x
  exact ⟨j,row_mem.mpr ⟨hj,(height_eq.mpr hu).symm⟩,by omega⟩

theorem Border.little (h : Border S x y M) :
    ∃ d∈dirs S x y, M d<4 := by
  by_contra! hh
  have hs := sum_le_sum hh
  rw [sum_const,smul_eq_mul,h.eq] at hs
  have := h.size
  omega

theorem Border.singles (h : Border S x y M) :
    ∃ i∈S, ∃ j∈S, x i≠x j ∧ (crowd S x i).card=1 ∧ (crowd S x j).card=1 := by
  obtain ⟨d,hd,ht⟩ := h.little
  obtain ⟨p,hp,q,hq,hpq,hg⟩ := mem_dirs.mp hd
  have hh : holds (lane S x y d p) x := (views_pos hp).mp (card_pos.mpr
    ⟨q,mem_filter.mpr ⟨mem_filter.mpr ⟨hq,hpq.symm⟩,(Parcel.symm ..).trans hg⟩⟩)
  have hs := h.full hd hp hh
  obtain ⟨i,hi,hw⟩ := row_singleton h.chart hp hh (hs.trans_lt ht)
  obtain ⟨j,hj,he⟩ : ∃ j∈S, j∉lane S x y d p := by
    by_contra! h₁
    have hn := card_le_card (show S ⊆ lane S x y d p from fun k => h₁ k)
    have := h.large
    omega
  by_cases ht₀ : M d ≤ 2
  · have hu := near_pair h.chart hp hq ((Gauge.slope_eq hpq).mp hg) hpq
    have := crowd_pos hp x
    have := crowd_pos hq x
    exact ⟨p,hp,q,hq,hpq,by omega,by omega⟩
  have h₁ : height x y d j ≠ height x y d p := fun hn => he (row_mem.mpr ⟨hj,hn⟩)
  have h₂ (k) (hk : k∈lane S x y d j) : x i≠x k := by
    intro hn
    have h₃ := lane_of_equal h.chart (row_mem.mp hi).1 (row_mem.mp hk).1 hn d
    exact h₁ ((row_mem.mp hk).2.symm.trans ((row_mem.mp h₃).2.trans (row_mem.mp hi).2))
  refine ⟨i,(row_mem.mp hi).1,?_⟩
  by_cases hw' : (crowd S x j).card=1
  · exact ⟨j,hj,h₂ _ (self hj ..),hw,hw'⟩
  have hw₀ := crowd_pos hj x
  have h₃ : 2<M d := by omega
  have h₄ := h.active hj (by omega) hd h₃
  obtain ⟨k,hk,hc⟩ := row_singleton h.chart hj h₄ ((h.full hd hj h₄).trans_lt ht)
  exact ⟨k,(row_mem.mp hk).1,h₂ k hk,hw,hc⟩

end Tight

end Directions
