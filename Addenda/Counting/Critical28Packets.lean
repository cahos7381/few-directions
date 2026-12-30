module

public import Addenda.Counting.Critical28Binary

/-!
# Counting the choices above a fixed cut of the support
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions
namespace Bands

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Petals Turn.Shapes
variable {P Q S T X Y : Finset ℂ} {F : PlaneMap} {h m n r k : ℕ}
    {x y z a b c u v t d : ℂ}

open Turn.Rim Corona
variable {L : ℕ} {G : PlaneMap}


namespace Critical

variable {A B C U V E W : Finset ℂ} {q p j : ℕ}

variable {𝓑 : Finset (Finset ℂ)}

theorem Split.sparse (s : Split A T h b) (f : Solution A T)
    (hr : RigidChoice T) (hh : 2≤h) : Sparse A h b := by
  obtain ⟨u,hs⟩ := s.low.sparse f.unit (by rw [f.labels];exact hr) hh
  rw [hs.single f.unit s.alone.1 s.small]
  exact hs

theorem Split.location (s : Split A T h b) (f : Solution A T)
    (g : Split B T h c) (i : Solution B T)
    (hr : RigidChoice T) (hh : 2≤h) : c=b ∨ c= -b := by
  obtain ⟨z,hz,hn⟩ := (s.sparse f hr hh).witness
  have hp : b*b∈proj h T := s.outer.labels.subset (mul_mem_mul s.alone.1 s.alone.1)
  rw [f.labels] at hn
  have he : z^h=c*c := by
    by_contra he
    rw [←i.labels] at hn hp
    exact hn ((g.sparse i hr hh).outer i.unit (hz.symm ▸ hp) he)
  exact sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [pow_two,pow_two,←he,hz])

theorem Split.label (s : Split A T h b) (hu : UnitSet A) : ‖b‖=1 :=
  power_unit hu _ _ s.alone.1

theorem Split.depth (s : Split A T h b) (g : Split B T h c) :
    (proj h A).card=(proj h B).card := by
  have := s.outer.width
  have := g.outer.width
  omega

theorem Split.internal (s : Split A T h b) (f : Solution A T) (g : Split B T h c)
    (i : Solution B T) : (slice h A b).card=(slice h B c).card := by
  have hv := s.size
  rw [s.depth g] at hv
  have := g.size
  have := f.width
  have := i.width
  omega

def Good (A T : Finset ℂ) (h : ℕ) (b : ℂ) : Prop :=
  Split A T h b ∧ (h=2 → LongRun (proj h A) ∨ Narrow (proj h T) (proj h A).card)

def pack (T : Finset ℂ) (h : ℕ) (b : ℂ) :=
  (catalogue T).filter (fun A => Good A T h b)

def row (T : Finset ℂ) (h : ℕ) :=
  (catalogue T).filter (fun A => ∃ b, Good A T h b)

theorem in_pack (hu : UnitSet T) (ho : Odd T.card) :
    A∈pack T h b ↔ Solution A T ∧ Good A T h b := by
  rw [pack,mem_filter,in_catalogue hu ho]

theorem in_row (hu : UnitSet T) (ho : Odd T.card) :
    A∈row T h ↔ Solution A T ∧ ∃ b, Good A T h b := by
  rw [row,mem_filter,in_catalogue hu ho]

theorem row_sub (ht : UnitSet T) (hr : RigidChoice T) (hh : 2≤h)
    (s : Split A T h b) (f : Solution A T) :
    row T h⊆pack T h b ∪ pack T h (-b) := by
  intro B hB
  obtain ⟨i,c,g⟩ := (in_row ht f.odd).mp hB
  rcases s.location f g.1 i hr hh with rfl|rfl
  · exact mem_union_left _ ((in_pack ht f.odd).mpr ⟨i,g⟩)
  exact mem_union_right _ ((in_pack ht f.odd).mpr ⟨i,g⟩)

theorem pack_count (ht : UnitSet T) (s : Split A T h b) (f : Solution A T) :
    (pack T h b).card ≤ ((pack T h b).image (proj h)).card * 2^((slice h A b).card+1) := by
  let C := pack T h b
  let g (p : Finset ℂ × Finset ℂ) := Phase.lift h (p.1.erase b) ∪ p.2
  have hu := slice_unit ht h (b*b)
  have hs : C ⊆ ((C.image (proj h)) ×ˢ (catalogue (slice h T (b*b)))).image g := by
    intro B hB
    have hg := ((in_pack ht f.odd).mp hB).2.1
    exact mem_image.mpr ⟨(proj h B,slice h B b),mem_product.mpr
      ⟨mem_image_of_mem _ hB,(in_catalogue hu s.inner.odd).mpr hg.inner⟩,hg.recover.symm⟩
  refine (card_le_card hs).trans (card_image_le.trans ?_)
  rw [card_product]
  exact Nat.mul_le_mul_left _ (count_bound hu s.rigid s.inner.width).le

theorem projected (ht : UnitSet T) (ho : Odd T.card) :
    ∀ X∈(pack T h b).image (proj h), Solution X (proj h T) ∧ Alone X b := by
  intro X hx
  obtain ⟨B,hB,rfl⟩ := mem_image.mp hx
  have hg := ((in_pack ht ho).mp hB).2.1
  exact ⟨hg.outer,hg.alone⟩

theorem pack_bound (ht : UnitSet T) (s : Split A T h b) (f : Solution A T) :
    (pack T h b).card ≤ 2^((proj h A).card-1+(slice h A b).card+1) := by
  rw [add_assoc,pow_add]
  exact (pack_count ht s f).trans (Nat.mul_le_mul_right _
    (choices (power_unit ht _) s.outer.width (s.label f.unit) (projected ht f.odd)))

end Critical

end Bands
end Directions
