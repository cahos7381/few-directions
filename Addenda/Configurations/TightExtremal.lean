module

public import Addenda.Configurations.TightAxis

/-!
# Maximum two omissions per direction for a complex extremal set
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

theorem clean_chart (h : Parcel.Clean S x y) (hn : 2<S.card) : Chart S x y := by
  obtain ⟨i,hi,j,hj,k,hk,hij,hik,hjk⟩ := two_lt_card.mp hn
  refine ⟨⟨i,hi,j,hj,k,hk,h.gen i hi j hj k hk hij hik hjk⟩,?_⟩
  intro i hi j hj he
  exact congrArg y (h.sep hi hj he)

theorem clean_count (h : Parcel.Clean S x y) (hn : 2<S.card) :
    S.card ≤ (dirs S x y).card := dirs_bound (clean_chart h hn) h.gen

theorem clean_exact (h : Parcel.Clean S x y) (hn : 2<S.card)
    (hm : (dirs S x y).card=S.card) : Exact S x y (fun _ => 2) := by
  have hc := clean_chart h hn
  have hs : Spectrum.Clean S x y := ⟨hc.spans,h.sep,h.gen⟩
  refine ⟨hc,fun d _ t _ => hs.two d t,?_⟩
  rw [sum_const,smul_eq_mul,hm,mul_comm]

theorem omissions (h : Parcel.Clean S x y) (hn : 2<S.card)
    (hm : (dirs S x y).card=S.card) (hd : d∈dirs S x y)
    (hs : A ⊆ S) (ha : ∀ i∈A, ¬holds (lane S x y d i) x) : A.card ≤ 2 := by
  have he := clean_exact h hn hm
  obtain ⟨u,v,f,ho,hf⟩ := normalize he.chart
  have hx (i) (hi : i∈A) := he.idle ho hf hd (hs hi) (ha i hi)
  by_contra! h₀
  obtain ⟨i,hi,j,hj,k,hk,hij,hik,hjk⟩ := two_lt_card.mp h₀
  have h₁ := h.ne (hs hi) (hs hj) hij
  have h₂ := h.ne (hs hi) (hs hk) hik
  have ht := normal_of_proj hf (along_slope h₁) h₁ ((hx i hi).trans (hx j hj).symm)
  have hu := normal_of_proj hf (along_slope h₂) h₂ ((hx i hi).trans (hx k hk).symm)
  exact hjk (h.unique (hs hi) (mem_erase.mpr ⟨hij.symm,hs hj⟩) (mem_erase.mpr
    ⟨hik.symm,hs hk⟩) (ht.unique hf.2.1 hu))

theorem partner (hi : i∈S) (hh : holds (lane S x y d i) x) :
    ∃ j∈S, x i≠x j ∧ Gauge.slope x y i j=d := by
  obtain ⟨k,hk,l,hl,hn⟩ := hh
  by_cases he : x i=x k
  · have ht : x i ≠ x l := fun h => hn (he.symm.trans h)
    exact ⟨l,(row_mem.mp hl).1,ht,(Gauge.slope_eq ht).mpr (row_along (self hi ..) hl)⟩
  exact ⟨k,(row_mem.mp hk).1,he,(Gauge.slope_eq he).mpr (row_along (self hi ..) hk)⟩

end Tight

end Directions
