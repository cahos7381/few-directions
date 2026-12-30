module

public import Addenda.Limits.ScaleMap

/-!
# A complex frame, slope-wise prediction errors and orthogonal lifts
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Spectrum

open scoped Classical
open Gauge Scale
variable {ι : Type} {S A B : Finset ι} {x y z u v : ι → ℂ} {i j k l : ι}
  {a b c d t : ℂ} {D E : Finset ℂ} {n m r : ℕ}
variable {f g : ℂ → ℂ} {w : ι → ℂ}

structure Clean (S : Finset ι) (x y : ι → ℂ) : Prop where
  spanning : spans S x y
  inj : Set.InjOn x ↑S
  gen : ∀ i∈S, ∀ j∈S, ∀ k∈S, i≠j → i≠k → j≠k → wedge x y i j k ≠ 0

theorem Clean.two (h : Clean S x y) (d t : ℂ) : (row S x y d t).card ≤ 2 := by
  by_contra! hn
  obtain ⟨i,hi,j,hj,k,hk,hij,hik,hjk⟩ := two_lt_card.mp hn
  have h₁ := row_along hj hi
  have h₂ := row_along hk hi
  unfold along at h₁ h₂
  apply h.gen i (row_sub _ _ _ _ _ hi) j (row_sub _ _ _ _ _ hj) k (row_sub _ _ _ _ _ hk)
    hij hik hjk
  rw [wedge,h₁,h₂]
  ring

structure Triple (S : Finset ι) (u v w : ι → ℂ) : Prop extends Ortho S u v where
  third : power S w = 1
  sw : ∑ i∈S, w i = 0
  wu : gram S w u = 0
  wv : gram S w v = 0

def loss (S : Finset ι) (x y z : ι → ℂ) (g : ℂ → ℂ) :=
  ∑ d∈dirs S x y, ∑ t∈S.image (height x y d),
    scatter (row S x y d t) (height x z (g d))

def energy (A : Finset ι) (u v w : ι → ℂ) := bill A u v + scatter A w

theorem Triple.energy_eq (h : Triple S u v w) :
    energy S u v w = 6*(S.card:ℝ) := by
  have hb : bill S u v = 4*(S.card:ℝ) := h.toOrtho.total
  rw [energy,hb,scatter_centered h.sw,h.third]
  ring

theorem scatter_rows (S : Finset ι) (x y z : ι → ℂ) (d : ℂ) :
    ∑ t∈S.image (height x y d), scatter (row S x y d t) z =
      ∑ i∈S, ∑ j∈S, if along x y d i j then normSq (z i-z j) else 0 := by
  rw [← row_sum S x y d (fun i => ∑ j∈S, if along x y d i j then normSq (z i-z j) else 0)]
  apply sum_congr rfl
  intro t _
  apply sum_congr rfl
  intro i hi
  rw [← sum_filter]
  congr 1
  ext j
  rw [row_mem,mem_filter,← height_eq,(row_mem.mp hi).2,eq_comm (a:=t)]

theorem split_scatter (h : Clean S x y) (z : ι → ℂ) :
    ∑ d∈dirs S x y, ∑ t∈S.image (height x y d), scatter (row S x y d t) z =
      scatter S z := by
  simp_rw [scatter_rows]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  by_cases he : x i = x j
  · simp [h.inj hi hj he]
  simp_rw [← Gauge.slope_eq he]
  simp [Finset.sum_ite_eq,here hi hj he]

theorem energy_scatter (A : Finset ι) (u v w : ι → ℂ) :
    energy A u v w = scatter A u + scatter A v + scatter A w := by
  simp only [energy,bill,lengthSq,scatter,sum_add_distrib]

theorem split (h : Clean S x y) (u v w : ι → ℂ) :
    ∑ d∈dirs S x y, ∑ t∈S.image (height x y d), energy (row S x y d t) u v w =
      energy S u v w := by
  simp only [energy_scatter,sum_add_distrib,split_scatter h]

end Spectrum

end Directions
