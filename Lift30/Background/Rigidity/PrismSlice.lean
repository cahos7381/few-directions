module

public import Lift30.Background.Rigidity.PrismAgreement

/-!
# One choice in each inverse pair of nonreal quotient points
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Rim

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Shapes Turn.Petals Turn.Critical Turn.Run
variable {P Q S V R A B C U W T : Finset ℂ} {F L : PlaneMap}
  {x y z v w u a b c g p q α β δ : ℂ} {i j k l h n m N r t d : ℕ}

def sides (r : ℕ) := roots (2*r) \ {1,-1}

theorem sides_mem : x∈sides r ↔ x∈roots (2*r) ∧ x^2≠1 := by
  rw [sides,mem_sdiff,mem_insert,mem_singleton,Ne,sq_eq_one_iff]

theorem signs (hr : 0<r) : ({1,-1} : Finset ℂ)⊆roots (2*r) := by
  have hp : 0<2*r := by omega
  exact insert_subset_iff.mpr ⟨one_mem_roots hp,singleton_subset_iff.mpr
    ((mem_roots hp).mpr (even_two_mul r).neg_one_pow)⟩

theorem sides_size (hr : 0<r) : (sides r).card=2*(r-1) := by
  rw [sides,card_sdiff_of_subset (signs hr),card_pair (by norm_num),card_roots (by omega)]
  omega

theorem inverse_side (hr : 0<r) (hx : x∈sides r) : x⁻¹∈sides r := by
  obtain ⟨hx,he⟩ := sides_mem.mp hx
  exact sides_mem.mpr ⟨inv_mem_roots (by omega) hx,by simpa only [inv_pow,inv_eq_one,ne_eq]⟩

structure Slice (U : Finset ℂ) (r : ℕ) : Prop where
  width : 0<r
  sub : U⊆sides r
  avoid : ∀ x∈U, x⁻¹∉U
  size : U.card=r-1

theorem inverse_free (ha : ∀ x∈U, x⁻¹∉U) : Disjoint U U⁻¹ := by
  refine disjoint_left.mpr fun x hx hy => ?_
  obtain ⟨y,ht,rfl⟩ := mem_inv.mp hy
  exact ha _ ht hx

theorem slice_iff (hr : 0<r) (hs : U⊆sides r) (ha : ∀ x∈U, x⁻¹∉U) :
    Slice U r ↔ ∀ x∈sides r, x∈U ∨ x⁻¹∈U := by
  have ht : U∪U⁻¹⊆sides r := by
    refine union_subset hs ?_
    intro z hz
    obtain ⟨y,hy,rfl⟩ := mem_inv.mp hz
    exact inverse_side hr (hs hy)
  have he : (U∪U⁻¹).card=2*U.card := by
    rw [card_union_of_disjoint (inverse_free ha),card_inv,two_mul]
  constructor
  · intro h x hx
    have hh := eq_of_subset_of_card_le ht (by rw [he,h.size,sides_size hr])
    rcases mem_union.mp (hh.symm.subset hx) with hx|hx
    · exact .inl hx
    obtain ⟨y,hy,rfl⟩ := mem_inv.mp hx
    exact .inr (by rwa [inv_inv])
  intro h
  have hh : sides r⊆U∪U⁻¹ := by
    intro x hx
    exact mem_union.mpr ((h _ hx).imp_right (fun h => mem_inv.mpr ⟨_,h,inv_inv _⟩))
  rw [Subset.antisymm ht hh,sides_size hr] at he
  exact ⟨hr,hs,ha,by omega⟩

theorem Slice.pick (h : Slice U r) : ∀ x∈sides r, x∈U ∨ x⁻¹∈U :=
  (slice_iff h.width h.sub h.avoid).mp h

theorem up_down (hr : 0<r) (hd : 0<d) : x∈roots (2*r*d) ↔ x^d∈roots (2*r) := by
  rw [mem_roots (by positivity),mem_roots (by positivity),←pow_mul,mul_comm d]

theorem get_root (hr : 0<r) (hd : 0<d) (hx : x∈roots (2*r)) :
    ∃ y∈roots (2*r*d), y^d=x := by
  obtain ⟨y,hy⟩ := root_exists hd (unit_ne (roots_unit (by omega) hx))
  exact ⟨y,(up_down hr hd).mpr (by rwa [hy]),hy⟩

end Turn.Rim

end Directions
