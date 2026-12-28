module

public import Directions.NearMinimum.LowRowsAttain

/-!
# Three rows on a punctured even polygon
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

namespace Library
open RimRows ManyRim
variable {L₀ L₁ : Finset Tri} {h : ℕ}

theorem avoid_gap (hh : 13≤h) (hz : IsPrimitiveRoot z h)
    (ha : x∈({1,-1,z} : Finset ℂ)) (hy : y∈tile (z^2) (z^4)) :
    y*x≠z⁻¹ := by
  have hq (i : ℕ) (hi : 0 < i) (hl : i≤12) : z^i≠1 := by
    intro he
    have := hz.pow_inj (by omega : i < h) (by omega : 0<h) (he.trans (pow_zero _).symm)
    omega
  have hs (i : ℕ) (hi : 1 ≤ i) (hl : i≤6) : z^i≠-1 := by
    intro he
    exact hq (i*2) (by omega) (by omega) (by rw [pow_mul,he];norm_num)
  intro he
  have ht : z*(y*x)=1 := by rw [he,mul_inv_cancel₀ (hz.ne_zero (by omega))]
  simp only [mem_insert,mem_singleton,tile] at ha hy
  rcases ha with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl
  · exact hq 1 (by decide) (by decide) (by linear_combination ht)
  · exact hq 3 (by decide) (by decide) (by linear_combination ht)
  · exact hq 5 (by decide) (by decide) (by linear_combination ht)
  · exact hs 1 (by decide) (by decide) (by linear_combination -ht)
  · exact hs 3 (by decide) (by decide) (by linear_combination -ht)
  · exact hs 5 (by decide) (by decide) (by linear_combination -ht)
  · exact hq 2 (by decide) (by decide) (by linear_combination ht)
  · exact hq 4 (by decide) (by decide) (by linear_combination ht)
  exact hq 6 (by decide) (by decide) (by linear_combination ht)

theorem avoid_products (hz : z≠0) (ha : x∈({1,-1,z} : Finset ℂ)) (hp : p≠z⁻¹)
    (hne : p∉(shapeRow (z^2) (z^4) x).pts) : x*p∉tile (z^2) (z^4) := by
  intro he
  simp only [mem_insert,mem_singleton] at ha
  rcases ha with rfl|rfl|rfl
  · exact hne (blocked (by norm_num) (by simpa [excluded] using he))
  · exact hne (blocked (by norm_num) (by simpa [excluded] using he))
  simp only [tile,mem_insert,mem_singleton] at he
  apply hne
  simp only [shapeRow,Tri.pts,mem_insert,mem_singleton]
  rcases he with he|he|he
  · exact (hp (mul_left_cancel₀ hz (he.trans (mul_inv_cancel₀ hz).symm))).elim
  · exact .inl (mul_left_cancel₀ hz (by linear_combination he))
  exact .inr (.inl (mul_left_cancel₀ hz (by linear_combination he)))

end Library

end CompleteViews

end Directions
