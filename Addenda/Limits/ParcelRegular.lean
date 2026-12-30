module

public import Addenda.Results.JamisonGauge
public import Directions.Conic.JetNodes

/-!
# Distinct complex projections and directions seen at one label
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Parcel

open scoped Classical
open Gauge Polynomial
variable {ι : Type} {S A B : Finset ι} {x y z u v : ι → ℂ} {i j k l : ι}
  {a b c d t : ℂ} {D E : Finset ℂ} {n m r : ℕ}
  {p q : ℂ[X]}

def general (S : Finset ι) (x y : ι → ℂ) :=
  ∀ i∈S, ∀ j∈S, ∀ k∈S, i ≠ j → i ≠ k → j ≠ k → wedge x y i j k ≠ 0

structure Clean (S : Finset ι) (x y : ι → ℂ) : Prop where
  sep : Set.InjOn x ↑S
  gen : general S x y

theorem Clean.subset (h : Clean S x y) (hs : A ⊆ S) : Clean A x y :=
  ⟨h.sep.mono (coe_subset.mpr hs),fun i hi j hj k hk =>
    h.gen i (hs hi) j (hs hj) k (hs hk)⟩

theorem Clean.ne (h : Clean S x y) (hi : i∈S) (hj : j∈S) (hne : i≠j) : x i≠x j :=
  fun he => hne (h.sep hi hj he)

theorem symm (x y : ι → ℂ) (i j : ι) : Gauge.slope x y i j=Gauge.slope x y j i := by
  rw [Gauge.slope,Gauge.slope,←neg_sub (y i),←neg_sub (x i),neg_div_neg_eq]

def seen (S : Finset ι) (x y : ι → ℂ) (i : ι) := (S.erase i).image (Gauge.slope x y i)

def missing (S : Finset ι) (x y : ι → ℂ) (i : ι) := dirs S x y \ seen S x y i

def slack (S : Finset ι) (x y : ι → ℂ) := (dirs S x y).card - (S.card-1)

theorem Clean.seen_sub (h : Clean S x y) (hi : i∈S) : seen S x y i ⊆ dirs S x y := by
  intro d hd
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hd
  obtain ⟨hn,hj⟩ := mem_erase.mp hj
  exact here hi hj (h.ne hi hj hn.symm)

theorem Clean.unique (h : Clean S x y) (hi : i∈S) :
    Set.InjOn (Gauge.slope x y i) ↑(S.erase i) := by
  intro j hj k hk he
  obtain ⟨hj',hj⟩ := mem_erase.mp hj
  obtain ⟨hk',hk⟩ := mem_erase.mp hk
  by_contra hn
  have he₁ := along_slope (y:=y) (h.ne hj hi hj')
  have he₂ := along_slope (y:=y) (h.ne hk hi hk')
  rw [symm,he] at he₁
  rw [symm] at he₂
  unfold along at he₁ he₂
  apply h.gen i hi j hj k hk hj'.symm hk'.symm hn
  rw [wedge,he₁,he₂]
  ring

theorem Clean.seen_card (h : Clean S x y) (hi : i∈S) : (seen S x y i).card=S.card-1 := by
  rw [seen,card_image_of_injOn (h.unique hi),card_erase_of_mem hi]

theorem Clean.missing_card (h : Clean S x y) (hi : i∈S) :
    (missing S x y i).card=slack S x y := by
  rw [missing,card_sdiff_of_subset (h.seen_sub hi),h.seen_card hi,slack]

end Parcel

end Directions
