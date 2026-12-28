module

public import Directions.NearMinimum.WireScale

/-!
# An explicit four-sevenths range using the internal incidence theorem
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Wiring

open scoped Classical
open Grid Corners Views Views.Spread Observers
variable {P A B V X Y : Finset ℂ} {S : Finset ℝ} {x y z t p q a b c d : ℂ}
    {n m k r i j l u v w g b₀ s e N M K : ℕ}

variable {α β C T D L : ℕ}

def near (n k : ℕ) := 10^84*(k+10)^7≤n^4

theorem near.bound (h : near n k) : RangeOK 9 1 5 32768 n k := by
  have hz : 0<k+10 := by omega
  constructor
  · apply Tenth.monotone_pow (by decide : (4:ℕ)≠0)
    apply le_trans _ h
    rw [span,←mul_assoc,mul_pow]
    exact Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_right hz (by decide))
  apply le_trans _ h
  rw [span,←mul_assoc 2 1000,mul_pow (2*1000),←mul_assoc]
  exact Nat.mul_le_mul_right _ (by norm_num)

theorem near.large (h : near n k) : span k≤n := by
  exact le_trans (Nat.le_mul_of_pos_left _ (by decide : 0<256*32768^3)) h.bound.size

theorem embedded (hg : General P) (hk : near P.card k) (hm : (lines P).card≤P.card+k) :
    ∃ F : PlaneMap, P.image F ⊆ Directions.roots (lines P).card :=
  polynomial_range Rich.ordinary_input (by decide) hk.bound hg hm

theorem dense_polygon {F : PlaneMap} (hd : 0<m) (hn : m+2<2*P.card)
    (hs : P.image F ⊆ Directions.roots m) :
    General P ∧ (lines P).card=m ∧ ∀ x∈P, Vertex P x := by
  have hh : OneLayer (P.image F) m :=
    OneLayer.of_dense hd hs (by rwa [card_image_of_injective _ F.injective])
  have hu : Phase.UnitSet (P.image F) := fun _ hx => roots_unit hd (hs hx)
  have hg : General P := by
    have h := hu.general.image_affine F.symm
    rwa [image_affine_symm] at h
  refine ⟨hg,?_,?_⟩
  · rw [←card_lines_affine F,card_lines]
    exact hh.card hd
  intro x hx
  exact (vertex_iff F).mp (unit_vertices hu.general hu (mem_image_of_mem _ hx))

end Wiring

end Directions
