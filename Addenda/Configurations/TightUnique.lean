module

public import Addenda.Configurations.TightSecond

/-!
# A nontrivial equality configuration has a single double site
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

theorem Border.common (h : Border S x y M) (hi : i∈S) (hj : j∈S)
    (hw : 2 ≤ (crowd S x i).card) (hw' : 2 ≤ (crowd S x j).card) : x i=x j := by
  obtain ⟨d,hd,hm⟩ := h.exists_major
  obtain ⟨a,ha,hm',hne⟩ := h.second hd hm
  by_contra hh
  have he (e) (h₁ : e∈dirs S x y) (h₂ : M e=(dirs S x y).card) : Gauge.slope x y i j=e := by
    have := h.lower
    have ht : 2<M e := by omega
    exact (Gauge.slope_eq hh).mpr (height_eq.mp (h.unique h₁ h₂ hi hj
      (h.active hi hw h₁ ht) (h.active hj hw' h₁ ht)))
  exact hne ((he a ha hm').symm.trans (he d hd hm))

theorem crowd_two (hi : i∈S) (hj : j∈S) (hne : i≠j) (he : x i=x j) :
    2 ≤ (crowd S x i).card :=
  one_lt_card.mpr ⟨i,crowd_mem hi x,j,mem_filter.mpr ⟨hj,he.symm⟩,hne⟩

theorem Border.only (h : Border S x y M) (hi : i∈S) (hj : j∈S)
    (hne : i≠j) (he : x i=x j) (hk : k∈S) (hki : k≠i) (hkj : k≠j) : isolated S x k := by
  intro l hl ht
  by_contra hn
  have hu := h.common hi hk (crowd_two hi hj hne he) (crowd_two hk hl hn ht)
  have hc : 2 < (crowd S x i).card := two_lt_card.mpr ⟨i,crowd_mem hi x,j,
    mem_filter.mpr ⟨hj,he.symm⟩,k,mem_filter.mpr ⟨hk,hu.symm⟩,hne,hki.symm,hkj.symm⟩
  exact hc.not_ge (h.double hi)

theorem Border.impossible (h : Border S x y (fun d => (bundle S x y u v d).card+1))
    (hp : Parcel.Clean S u v) (hi : i∈S) (hj : j∈S) (hne : i≠j) (he : x i=x j) :
    False := by
  obtain ⟨d,hd,hm⟩ := h.exists_major
  have hg := h.lower
  have hh := h.active hi (crowd_two hi hj hne he) hd (by omega)
  have ha := h.full hd hi hh
  have hs : lane S x y d i ⊆ S := row_sub ..
  have hw := one_pair (hp.subset hs) (self hi ..) (lane_of_equal h.chart hi hj he d) hne
    (by omega) (bundle_covers S x y u v d (height x y d i))
    (fun k hk hki hkj l hl => h.only hi hj hne he (hs hk) hki hkj l (hs hl))
  omega

end Tight

end Directions
